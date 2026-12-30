#!/usr/bin/env python3
"""
Reproducible figure generator for binary MOFS F(n; n/2, n/2) bounds and
base-field Quartic Reflection anatomy.
Zero external Python dependencies (Python 3.10+ stdlib SVG + headless Chrome
PNG rasterizer + pure-stdlib RGB zlib-9 compression and 300-DPI pHYs metadata).

Generates:
  - figures/fig1_mofs_landscape.png (<= 150,000 bytes)
  - figures/fig2_quartic_reflection_anatomy.png (<= 150,000 bytes)
"""

import math
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zlib

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verification"))

from generate_all import (  # noqa: E402
    ALL_15_ORDERS,
    FiniteField,
    is_prime,
    prime_power_factors,
    quartic_reflection,
    verify_algebraic_criteria,
    build_seed_square,
)

CHROME_BIN = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"


def xml_escape(text: str) -> str:
    return (
        text.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


def _png_chunk(ctype: bytes, data: bytes) -> bytes:
    crc = zlib.crc32(ctype + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + ctype + data + struct.pack(">I", crc)


def _paeth(a: int, b: int, c: int) -> int:
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def _median_cut_palette(color_counts: dict[tuple[int, int, int], int], max_colors: int = 256) -> list[tuple[int, int, int]]:
    """Build a crisp <= 256-color palette via weighted median cut, preserving exact dominant colors."""
    if len(color_counts) <= max_colors:
        return list(color_counts.keys())

    # Reserve exact colors for the top 32 most frequent flat fill/text/background colors
    sorted_items = sorted(color_counts.items(), key=lambda kv: -kv[1])
    reserved = [c for c, _ in sorted_items[:32]]
    reserved_set = set(reserved)
    rem = [(c, w) for c, w in sorted_items[32:]]
    target_boxes = max_colors - len(reserved)
    if not rem:
        return reserved

    boxes: list[list[tuple[tuple[int, int, int], int]]] = [rem]
    while len(boxes) < target_boxes:
        # Pick box with largest weighted channel range
        best_idx = -1
        best_score = -1
        best_ch = 0
        for bi, box in enumerate(boxes):
            if len(box) <= 1:
                continue
            r_min = min(c[0] for c, _ in box)
            r_max = max(c[0] for c, _ in box)
            g_min = min(c[1] for c, _ in box)
            g_max = max(c[1] for c, _ in box)
            b_min = min(c[2] for c, _ in box)
            b_max = max(c[2] for c, _ in box)
            ranges = (r_max - r_min, g_max - g_min, b_max - b_min)
            ch = max(range(3), key=lambda k: ranges[k])
            if ranges[ch] == 0:
                continue
            w_sum = sum(w for _, w in box)
            score = ranges[ch] * (w_sum ** 0.5)
            if score > best_score:
                best_score = score
                best_idx = bi
                best_ch = ch
        if best_idx < 0:
            break
        box = boxes.pop(best_idx)
        box.sort(key=lambda cw: cw[0][best_ch])
        total_w = sum(w for _, w in box)
        acc = 0
        split = 1
        for i_b, (_, w) in enumerate(box):
            acc += w
            if acc * 2 >= total_w and i_b >= 1:
                split = i_b
                break
        if split >= len(box):
            split = len(box) // 2
        boxes.append(box[:split])
        boxes.append(box[split:])

    palette = list(reserved)
    for box in boxes:
        tw = sum(w for _, w in box)
        r = round(sum(c[0] * w for c, w in box) / tw)
        g = round(sum(c[1] * w for c, w in box) / tw)
        b = round(sum(c[2] * w for c, w in box) / tw)
        col = (r, g, b)
        if col not in reserved_set:
            palette.append(col)
            reserved_set.add(col)
    return palette[:max_colors]


def optimize_png_indexed_dpi(png_bytes: bytes, dpi: int = 300) -> bytes:
    """Decode Chrome PNG and re-encode as a crisp 256-color indexed PNG with zlib-9 and pHYs DPI."""
    assert png_bytes[:8] == b"\x89PNG\r\n\x1a\n"
    pos = 8
    width = height = bit_depth = color_type = 0
    idat_parts: list[bytes] = []
    while pos < len(png_bytes):
        length = struct.unpack(">I", png_bytes[pos : pos + 4])[0]
        ctype = png_bytes[pos + 4 : pos + 8]
        cdata = png_bytes[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            width, height, bit_depth, color_type, _, _, _ = struct.unpack(">IIBBBBB", cdata)
        elif ctype == b"IDAT":
            idat_parts.append(cdata)

    assert bit_depth == 8 and color_type in (2, 6), f"Unsupported PNG format: {bit_depth}, {color_type}"
    bpp = 4 if color_type == 6 else 3
    stride = width * bpp
    raw = zlib.decompress(b"".join(idat_parts))

    # Reconstruct unfiltered scanlines
    rows: list[bytearray] = []
    prev = bytearray(stride)
    idx = 0
    for _ in range(height):
        ftype = raw[idx]
        idx += 1
        line = bytearray(raw[idx : idx + stride])
        idx += stride
        if ftype == 1:
            for i in range(bpp, stride):
                line[i] = (line[i] + line[i - bpp]) & 0xFF
        elif ftype == 2:
            for i in range(stride):
                line[i] = (line[i] + prev[i]) & 0xFF
        elif ftype == 3:
            for i in range(stride):
                left = line[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + ((left + prev[i]) >> 1)) & 0xFF
        elif ftype == 4:
            for i in range(stride):
                left = line[i - bpp] if i >= bpp else 0
                up = prev[i]
                up_left = prev[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + _paeth(left, up, up_left)) & 0xFF
        rows.append(line)
        prev = line

    # Count distinct RGB colors across all pixels
    color_counts: dict[tuple[int, int, int], int] = {}
    for line in rows:
        for i in range(0, stride, bpp):
            col = (line[i], line[i + 1], line[i + 2])
            color_counts[col] = color_counts.get(col, 0) + 1

    palette = _median_cut_palette(color_counts, max_colors=256)
    exact_map = {col: pi for pi, col in enumerate(palette)}

    # Map every distinct RGB color in the image to its nearest palette index once
    lut: dict[tuple[int, int, int], int] = {}
    for col in color_counts:
        if col in exact_map:
            lut[col] = exact_map[col]
        else:
            r, g, b = col
            best_i = 0
            best_d = 10**9
            for pi, (pr, pg, pb) in enumerate(palette):
                dr = r - pr
                dg = g - pg
                db = b - pb
                d = dr * dr + dg * dg + db * db
                if d < best_d:
                    best_d = d
                    best_i = pi
            lut[col] = best_i

    # Encode scanlines with PNG filter 0 (best for flat indexed graphics) vs Up filter
    out_stream = bytearray()
    for line in rows:
        out_stream.append(0)
        for i in range(0, stride, bpp):
            out_stream.append(lut[(line[i], line[i + 1], line[i + 2])])

    plte = bytearray()
    for r, g, b in palette:
        plte.extend((r, g, b))

    ihdr = struct.pack(">IIBBBBB", width, height, 8, 3, 0, 0, 0)
    ppm = round(dpi / 0.0254)
    phys = struct.pack(">IIB", ppm, ppm, 1)
    comp = zlib.compress(bytes(out_stream), level=9)

    return (
        b"\x89PNG\r\n\x1a\n"
        + _png_chunk(b"IHDR", ihdr)
        + _png_chunk(b"PLTE", bytes(plte))
        + _png_chunk(b"pHYs", phys)
        + _png_chunk(b"IDAT", comp)
        + _png_chunk(b"IEND", b"")
    )


def render_svg_to_png(
    svg_text: str, out_png: Path, width: int, height: int, scale: float = 1.0, dpi: int = 300
) -> None:
    """Render SVG text via headless Chrome and write optimized 300-DPI RGB PNG."""
    assert "\u2014" not in svg_text and "\u2013" not in svg_text, "Forbidden em/en dash detected in SVG!"

    html = f"""<!DOCTYPE html>
<html>
<head>
<meta charset="utf-8">
<style>
  * {{ margin: 0; padding: 0; box-sizing: border-box; }}
  html, body {{
    width: {width}px;
    height: {height}px;
    overflow: hidden;
    background: #FFFFFF;
  }}
  svg {{
    display: block;
    width: {width}px;
    height: {height}px;
  }}
</style>
</head>
<body>
{svg_text}
</body>
</html>
"""
    out_png.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        html_path = tmp / "render.html"
        raw_png = tmp / "raw.png"
        html_path.write_text(html, encoding="utf-8")

        cmd = [
            CHROME_BIN,
            "--headless=new",
            "--disable-gpu",
            "--hide-scrollbars",
            f"--force-device-scale-factor={scale}",
            f"--window-size={width},{height}",
            f"--screenshot={raw_png}",
            html_path.as_uri(),
        ]
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        png_bytes = optimize_png_indexed_dpi(raw_png.read_bytes(), dpi=dpi)
        out_png.write_bytes(png_bytes)


def build_fig1_svg() -> tuple[str, int, int]:
    """Build Figure 1: Two-panel MOFS(n; n/2, n/2) landscape and growth-factor chart."""
    W, H = 1600, 740
    els: list[str] = []

    def add(s: str) -> None:
        els.append(s)

    add(f'<rect x="0" y="0" width="{W}" height="{H}" fill="#FFFFFF"/>')

    add(
        f'<text x="{W/2:.1f}" y="38" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="21" font-weight="700" fill="#111827">'
        "Binary MOFS F(n; n/2, n/2) Bounds Landscape &amp; World-Record Growth (n = 2 mod 4)"
        "</text>"
    )

    # =========================================================================
    # PANEL A (Left): Bounds Landscape (log-y, n = 6..250)
    # =========================================================================
    ax0, ay0, ax1, ay1 = 95.0, 92.0, 905.0, 645.0
    n_min, n_max = 0.0, 254.0
    log_ymin, log_ymax = math.log10(4.5), math.log10(110000.0)

    def px_a(n_val: float) -> float:
        return ax0 + (n_val - n_min) / (n_max - n_min) * (ax1 - ax0)

    def py_a(k_val: float) -> float:
        lv = math.log10(max(k_val, 1.0))
        return ay1 - (lv - log_ymin) / (log_ymax - log_ymin) * (ay1 - ay0)

    add(
        f'<text x="{(ax0+ax1)/2:.1f}" y="72" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="15.5" font-weight="700" fill="#1F2937">'
        "A. Lower &amp; Upper Bounds for n = 2 (mod 4), n = 6..250"
        "</text>"
    )

    add(
        f'<rect x="{ax0}" y="{ay0}" width="{ax1-ax0}" height="{ay1-ay0}" '
        'fill="#FAFBFC" stroke="#CBD5E1" stroke-width="1.2"/>'
    )

    # Horizontal log gridlines & ticks
    for p10 in [1, 2, 3, 4, 5]:
        val = 10**p10
        y = py_a(val)
        add(f'<line x1="{ax0}" y1="{y:.2f}" x2="{ax1}" y2="{y:.2f}" stroke="#E2E8F0" stroke-width="1"/>')
        add(f'<line x1="{ax0-6}" y1="{y:.2f}" x2="{ax0}" y2="{y:.2f}" stroke="#334155" stroke-width="1.2"/>')
        lbl = f"10^{p10}" if p10 >= 5 else f"{val:,}"
        add(
            f'<text x="{ax0-11}" y="{y+4.5:.2f}" text-anchor="end" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" fill="#334155">'
            f"{lbl}</text>"
        )
        if p10 < 5:
            for mult in [2, 3, 5]:
                mv = mult * val
                if mv <= 105000:
                    my = py_a(mv)
                    add(
                        f'<line x1="{ax0}" y1="{my:.2f}" x2="{ax1}" y2="{my:.2f}" '
                        'stroke="#F1F5F9" stroke-width="0.7"/>'
                    )

    # Vertical gridlines & ticks
    for nv in [10, 50, 100, 150, 200, 250]:
        x = px_a(nv)
        add(f'<line x1="{x:.2f}" y1="{ay0}" x2="{x:.2f}" y2="{ay1}" stroke="#E2E8F0" stroke-width="1"/>')
        add(f'<line x1="{x:.2f}" y1="{ay1}" x2="{x:.2f}" y2="{ay1+6}" stroke="#334155" stroke-width="1.2"/>')
        add(
            f'<text x="{x:.2f}" y="{ay1+22}" text-anchor="middle" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" fill="#334155">'
            f"{nv}</text>"
        )

    add(
        f'<text x="{(ax0+ax1)/2:.1f}" y="{ay1+48}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="13.5" font-weight="600" fill="#1F2937">'
        "Square Order n (n = 2 mod 4)"
        "</text>"
    )
    add(
        f'<text x="28" y="{(ay0+ay1)/2:.1f}" text-anchor="middle" '
        f'transform="rotate(-90 28 {(ay0+ay1)/2:.1f})" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="13.5" font-weight="600" fill="#1F2937">'
        "Number of Mutually Orthogonal Squares k (log scale)"
        "</text>"
    )

    add(
        f'<defs><clipPath id="clipA"><rect x="{ax0}" y="{ay0}" width="{ax1-ax0}" height="{ay1-ay0}"/></clipPath></defs>'
    )
    add('<g clip-path="url(#clipA)">')

    n_grid = list(range(6, 251, 4))

    # 1. Established general upper bound F(n) <= (n - 1)^2 - 1 (Britz et al., 2020)
    pts_ub = " ".join(f"{px_a(n):.2f},{py_a((n - 1)**2 - 1):.2f}" for n in n_grid)
    add(
        f'<polyline points="{pts_ub}" fill="none" stroke="#475569" stroke-width="2.0" '
        'stroke-dasharray="7,4"/>'
    )

    # 2. Direct quadratic guide curve n^2 / 4 (k = q^2 at n = 2q)
    pts_q2 = " ".join(f"{px_a(n):.2f},{py_a((n * n) / 4.0):.2f}" for n in n_grid)
    add(
        f'<polyline points="{pts_q2}" fill="none" stroke="#93C5FD" stroke-width="1.5" '
        'stroke-dasharray="3,3"/>'
    )

    # 3. Uniform asymptotic n^2 / 16 curve (Theorem 5.1)
    pts_asym = " ".join(f"{px_a(n):.2f},{py_a((n * n) / 16.0):.2f}" for n in n_grid)
    add(f'<polyline points="{pts_asym}" fill="none" stroke="#DC2626" stroke-width="2.3"/>')

    # 4. Explicit constant floor k >= 961 (n >= 90, Theorem 6.1(2))
    add(
        f'<line x1="{px_a(90):.2f}" y1="{py_a(961):.2f}" x2="{px_a(250):.2f}" y2="{py_a(961):.2f}" '
        'stroke="#7C3AED" stroke-width="2.6"/>'
    )
    add(
        f'<circle cx="{px_a(90):.2f}" cy="{py_a(961):.2f}" r="4.2" fill="#7C3AED" stroke="#FFFFFF" stroke-width="1.2"/>'
    )

    # 5. Prior v1.0.0 baseline: direct q = 5..13 (k <= 169) and k >= 169 floor for n >= 38
    add(
        f'<line x1="{px_a(38):.2f}" y1="{py_a(169):.2f}" x2="{px_a(250):.2f}" y2="{py_a(169):.2f}" '
        'stroke="#D97706" stroke-width="2.0" stroke-dasharray="5,3"/>'
    )
    for q_prev in [5, 7, 9, 11, 13]:
        x_p, y_p = px_a(2 * q_prev), py_a(q_prev * q_prev)
        add(
            f'<rect x="{x_p-4.5:.2f}" y="{y_p-4.5:.2f}" width="9" height="9" '
            'fill="none" stroke="#D97706" stroke-width="1.8"/>'
        )

    # 6. Elementary zero-PNT bound max(r, floor(r^2 / (25 + 10 floor(log2 r)))) (Theorem 4.3)
    pts_elem = []
    for n in n_grid:
        r = n // 2
        k_el = max(r, (r * r) // (25 + 10 * (r.bit_length() - 1)))
        pts_elem.append(f"{px_a(n):.2f},{py_a(k_el):.2f}")
    add(
        f'<polyline points="{" ".join(pts_elem)}" fill="none" stroke="#059669" stroke-width="2.4"/>'
    )

    # 7. Rahim & Cavenagh (2023) p - 1 for odd primes p = n/2 <= 125
    for n in n_grid:
        r = n // 2
        if is_prime(r) and r >= 7:
            x_rc, y_rc = px_a(n), py_a(r - 1)
            add(
                f'<polygon points="{x_rc:.2f},{y_rc-3.8:.2f} {x_rc-3.6:.2f},{y_rc+3.0:.2f} {x_rc+3.6:.2f},{y_rc+3.0:.2f}" '
                'fill="none" stroke="#92400E" stroke-width="1.3"/>'
            )

    # 8. Theorem 3.1 (q = 1 mod 4 prime powers > 41 up to 125): hollow blue circles
    for q in range(45, 126, 4):
        if prime_power_factors(q) is not None:
            x_q, y_q = px_a(2 * q), py_a(q * q)
            add(
                f'<circle cx="{x_q:.2f}" cy="{y_q:.2f}" r="3.6" fill="#FFFFFF" '
                'stroke="#1D4ED8" stroke-width="1.6"/>'
            )

    # 9. 15 Verified Direct Witnesses (q = 3..41)
    for q in ALL_15_ORDERS:
        x_q, y_q = px_a(2 * q), py_a(q * q)
        if q % 4 == 1:
            add(
                f'<circle cx="{x_q:.2f}" cy="{y_q:.2f}" r="4.6" fill="#1D4ED8" '
                'stroke="#FFFFFF" stroke-width="1.1"/>'
            )
        else:
            add(
                f'<polygon points="{x_q:.2f},{y_q-5.4:.2f} {x_q+5.4:.2f},{y_q:.2f} '
                f'{x_q:.2f},{y_q+5.4:.2f} {x_q-5.4:.2f},{y_q:.2f}" '
                'fill="#0D9488" stroke="#FFFFFF" stroke-width="1.1"/>'
            )

    # 10. Britz et al. (2020) F(6) = 17 (5-point star)
    bx, by = px_a(6), py_a(17)
    star_pts = []
    for i in range(10):
        ang = -math.pi / 2 + i * math.pi / 5
        rad = 7.2 if i % 2 == 0 else 3.1
        star_pts.append(f"{bx + rad * math.cos(ang):.2f},{by + rad * math.sin(ang):.2f}")
    add(
        f'<polygon points="{" ".join(star_pts)}" fill="#F59E0B" stroke="#78350F" stroke-width="1.1"/>'
    )

    # Annotations positioned in open whitespace
    add(
        f'<text x="{px_a(138):.1f}" y="{py_a(48000):.1f}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#475569">'
        "Upper bound F(n) &lt;= (n - 1)^2 - 1"
        "</text>"
    )
    q41_x, q41_y = px_a(82), py_a(1681)
    box_x, box_y = px_a(16), py_a(58000)
    add(
        f'<line x1="{box_x + 120:.1f}" y1="{box_y + 38:.1f}" x2="{q41_x - 3:.1f}" y2="{q41_y - 5:.1f}" '
        'stroke="#1D4ED8" stroke-width="1.3"/>'
    )
    add(
        f'<rect x="{box_x:.1f}" y="{box_y:.1f}" width="198" height="38" rx="5" '
        'fill="#EFF6FF" stroke="#1D4ED8" stroke-width="1.2"/>'
    )
    add(
        f'<text x="{box_x + 9:.1f}" y="{box_y + 15:.1f}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.2" font-weight="700" fill="#1E3A8A">'
        "Verified World Record: q = 41"
        "</text>"
    )
    add(
        f'<text x="{box_x + 9:.1f}" y="{box_y + 30:.1f}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="10.5" fill="#1E40AF">'
        "n = 82, k = 1,681 (1.41M pairs)"
        "</text>"
    )
    add(
        f'<text x="{px_a(162):.1f}" y="{py_a(3550):.1f}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#DC2626">'
        "Asymptotic n^2 / 16"
        "</text>"
    )
    add(
        f'<text x="{px_a(164):.1f}" y="{py_a(1150):.1f}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#7C3AED">'
        "Explicit floor k &gt;= 961 (n &gt;= 90)"
        "</text>"
    )
    add(
        f'<text x="{px_a(76):.1f}" y="{py_a(208):.1f}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" font-weight="700" fill="#B45309">'
        "Prior v1.0.0 floor k &gt;= 169"
        "</text>"
    )
    add(
        f'<text x="{px_a(246):.1f}" y="{py_a(235):.1f}" text-anchor="end" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" font-weight="700" fill="#059669">'
        "Zero-PNT Omega(n^2 / log n)"
        "</text>"
    )
    add(
        f'<line x1="{bx+4:.1f}" y1="{by+5:.1f}" x2="{px_a(20):.1f}" y2="{py_a(6.8):.1f}" '
        'stroke="#78350F" stroke-width="1.0"/>'
    )
    add(
        f'<text x="{px_a(22):.1f}" y="{py_a(6.2):.1f}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="10.2" font-weight="700" fill="#78350F">'
        "Britz et al. (2020): F(6) = 17"
        "</text>"
    )

    add("</g>")  # end clipA

    # 2-Column Legend Box in Panel A bottom-right open whitespace
    lx, ly, lw, lh = 368.0, 540.0, 528.0, 96.0
    add(
        f'<rect x="{lx}" y="{ly}" width="{lw}" height="{lh}" rx="6" '
        'fill="#FFFFFF" fill-opacity="0.97" stroke="#CBD5E1" stroke-width="1.1"/>'
    )
    legend_items = [
        ("circle_fill", "#1D4ED8", "Verified q = 1 (mod 4) direct (k = q^2)"),
        ("diamond_fill", "#0D9488", "Verified q = 3 (mod 4) cert (k = q^2)"),
        ("circle_open", "#1D4ED8", "Theorem 3.1: prime powers q = 1 (mod 4)"),
        ("line", "#7C3AED", "Explicit floor: k >= 961 (n >= 90)"),
        ("line", "#059669", "Zero-PNT: max(r, r^2/(25+10 log2 r))"),
        ("line", "#DC2626", "Uniform asymptotic: liminf >= 1/16"),
        ("sq_dash", "#D97706", "Prior v1.0.0 (q = 5..13; floor 169)"),
        ("tri_open", "#92400E", "Rahim & Cavenagh (2023): k = p - 1"),
    ]
    for idx_l, (kind, color, label) in enumerate(legend_items):
        col_i = idx_l // 4
        row_i = idx_l % 4
        row_y = ly + 20.0 + row_i * 21.5
        sx = lx + 13 + col_i * 268
        if kind == "circle_fill":
            add(f'<circle cx="{sx+6}" cy="{row_y-3.5}" r="4.0" fill="{color}"/>')
        elif kind == "circle_open":
            add(f'<circle cx="{sx+6}" cy="{row_y-3.5}" r="3.6" fill="#FFFFFF" stroke="{color}" stroke-width="1.6"/>')
        elif kind == "diamond_fill":
            add(
                f'<polygon points="{sx+6},{row_y-8.0} {sx+10.5},{row_y-3.5} {sx+6},{row_y+1.0} {sx+1.5},{row_y-3.5}" '
                f'fill="{color}"/>'
            )
        elif kind == "line":
            add(f'<line x1="{sx-3}" y1="{row_y-3.5}" x2="{sx+15}" y2="{row_y-3.5}" stroke="{color}" stroke-width="2.4"/>')
        elif kind == "sq_dash":
            add(
                f'<line x1="{sx-3}" y1="{row_y-3.5}" x2="{sx+15}" y2="{row_y-3.5}" '
                f'stroke="{color}" stroke-width="1.8" stroke-dasharray="4,2"/>'
            )
            add(f'<rect x="{sx+2.5}" y="{row_y-7}" width="7" height="7" fill="none" stroke="{color}" stroke-width="1.6"/>')
        elif kind == "tri_open":
            add(
                f'<polygon points="{sx+6},{row_y-7.0} {sx+2.5},{row_y-0.5} {sx+9.5},{row_y-0.5}" '
                f'fill="none" stroke="{color}" stroke-width="1.4"/>'
            )
        add(
            f'<text x="{sx+22}" y="{row_y}" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="10.4" fill="#1F2937">'
            f"{xml_escape(label)}</text>"
        )

    add(f'<line x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay1}" stroke="#334155" stroke-width="1.4"/>')
    add(f'<line x1="{ax0}" y1="{ay1}" x2="{ax1}" y2="{ay1}" stroke="#334155" stroke-width="1.4"/>')

    # =========================================================================
    # PANEL B (Right): Growth Factors across all 15 Verified Direct Orders
    # =========================================================================
    bx0, by0, bx1, by1 = 995.0, 92.0, 1555.0, 645.0
    ymax_b = 48.0

    def px_b(i_ord: int) -> float:
        return bx0 + (i_ord + 0.65) / (len(ALL_15_ORDERS) + 0.3) * (bx1 - bx0)

    def py_b(val: float) -> float:
        return by1 - (val / ymax_b) * (by1 - by0)

    add(
        f'<text x="{(bx0+bx1)/2:.1f}" y="72" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="15.5" font-weight="700" fill="#1F2937">'
        "B. Growth vs Best Implied Peer-Reviewed Bound (15 Orders)"
        "</text>"
    )
    add(
        f'<rect x="{bx0}" y="{by0}" width="{bx1-bx0}" height="{by1-by0}" '
        'fill="#FAFBFC" stroke="#CBD5E1" stroke-width="1.2"/>'
    )

    for yv in [0, 5, 10, 15, 20, 25, 30, 35, 40, 45]:
        y = py_b(yv)
        add(f'<line x1="{bx0}" y1="{y:.2f}" x2="{bx1}" y2="{y:.2f}" stroke="#E2E8F0" stroke-width="1"/>')
        add(f'<line x1="{bx0-5}" y1="{y:.2f}" x2="{bx0}" y2="{y:.2f}" stroke="#334155" stroke-width="1.2"/>')
        add(
            f'<text x="{bx0-10}" y="{y+4.2:.2f}" text-anchor="end" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" fill="#334155">'
            f"{yv}x</text>"
        )

    y_one = py_b(1.0)
    add(
        f'<line x1="{bx0}" y1="{y_one:.2f}" x2="{bx1}" y2="{y_one:.2f}" '
        'stroke="#94A3B8" stroke-width="1.3" stroke-dasharray="4,3"/>'
    )

    def prior_peer_record(q_val: int) -> int:
        if is_prime(q_val):
            return max(17, q_val - 1)
        if q_val in (25, 27):
            # Rahim & Cavenagh (2023) p=23 (n=46, k=22) + Britz et al. (2020) Lemma 22 & Thm 23 borders (b=2, 4)
            return 22
        return 17

    bar_w = 11.5
    for idx_q, q in enumerate(ALL_15_ORDERS):
        cx = px_b(idx_q)
        prior_ratio = (q * q) / prior_peer_record(q)
        prev_ratio = (q * q) / 169.0

        y_rc = py_b(prior_ratio)
        y_prev = py_b(prev_ratio)

        rc_color = "#2563EB" if q % 4 == 1 else "#0D9488"
        add(
            f'<rect x="{cx-bar_w-1:.2f}" y="{y_rc:.2f}" width="{bar_w}" height="{by1-y_rc:.2f}" '
            f'rx="1.5" fill="{rc_color}" fill-opacity="0.88"/>'
        )
        add(
            f'<rect x="{cx+1:.2f}" y="{y_prev:.2f}" width="{bar_w}" height="{by1-y_prev:.2f}" '
            'rx="1.5" fill="#F59E0B" fill-opacity="0.92"/>'
        )

        add(f'<line x1="{cx:.2f}" y1="{by1}" x2="{cx:.2f}" y2="{by1+5}" stroke="#334155" stroke-width="1.1"/>')
        lbl_color = "#1E40AF" if q % 4 == 1 else "#0F766E"
        add(
            f'<text x="{cx:.2f}" y="{by1+20}" text-anchor="middle" '
            f'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="600" fill="{lbl_color}">'
            f"{q}</text>"
        )

    for idx_q in [5, 9, 10, 12, 13, 14]:  # q = 13, 25, 27, 31, 37, 41
        q = ALL_15_ORDERS[idx_q]
        cx = px_b(idx_q)
        prior_ratio = (q * q) / prior_peer_record(q)
        prev_ratio = (q * q) / 169.0
        y_rc = py_b(prior_ratio)
        y_prev = py_b(prev_ratio)
        rc_color = "#1E3A8A" if q % 4 == 1 else "#115E59"
        add(
            f'<text x="{cx-bar_w/2-1:.2f}" y="{y_rc-5:.2f}" text-anchor="middle" '
            f'font-family="Helvetica Neue, Arial, sans-serif" font-size="9.6" font-weight="700" fill="{rc_color}">'
            f"{prior_ratio:.1f}x</text>"
        )
        if idx_q in (5, 12, 14):
            prev_lbl = "9.95x" if idx_q == 14 else f"{prev_ratio:.1f}x"
            x_off = 3.5 if idx_q == 5 else (4.2 if idx_q == 14 else 2.2)
            f_sz = "8.8" if idx_q == 14 else "9.4"
            add(
                f'<text x="{cx+bar_w/2+x_off:.2f}" y="{y_prev-6:.2f}" text-anchor="middle" '
                f'font-family="Helvetica Neue, Arial, sans-serif" font-size="{f_sz}" font-weight="700" fill="#B45309">'
                f"{prev_lbl}</text>"
            )

    blx, bly, blw, blh = bx0 + 12, by0 + 14, 322, 102
    add(
        f'<rect x="{blx}" y="{bly}" width="{blw}" height="{blh}" rx="6" '
        'fill="#FFFFFF" fill-opacity="0.96" stroke="#CBD5E1" stroke-width="1.1"/>'
    )
    b_leg = [
        ("#2563EB", "vs implied peer-rev. bound (q = 1 mod 4)"),
        ("#0D9488", "vs implied peer-rev. bound (q = 3 mod 4)"),
        ("#F59E0B", "vs prior v1.0.0 max: k / 169 (reaches 9.95x)"),
    ]
    for i_b, (col, txt) in enumerate(b_leg):
        ry = bly + 20 + i_b * 22
        add(f'<rect x="{blx+11}" y="{ry-10}" width="12" height="11" rx="2" fill="{col}"/>')
        add(
            f'<text x="{blx+29}" y="{ry}" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="10.2" fill="#1F2937">'
            f"{xml_escape(txt)}</text>"
        )
    add(
        f'<text x="{blx+11}" y="{bly+89}" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="9.4" fill="#475569">'
        "Implied bound: max(17, p-1) prime; 22 at q=25,27; 17 at q=9"
        "</text>"
    )

    add(
        f'<text x="{(bx0+bx1)/2:.1f}" y="{by1+48}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="13.5" font-weight="600" fill="#1F2937">'
        "Verified Prime-Power Order q (blue: 1 mod 4; teal: 3 mod 4)"
        "</text>"
    )
    add(
        f'<text x="{bx0-48:.1f}" y="{(by0+by1)/2:.1f}" text-anchor="middle" '
        f'transform="rotate(-90 {bx0-48:.1f} {(by0+by1)/2:.1f})" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="13.5" font-weight="600" fill="#1F2937">'
        "Multiplicative Improvement Factor"
        "</text>"
    )

    add(f'<line x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by1}" stroke="#334155" stroke-width="1.4"/>')
    add(f'<line x1="{bx0}" y1="{by1}" x2="{bx1}" y2="{by1}" stroke="#334155" stroke-width="1.4"/>')

    add(
        f'<text x="{W/2:.1f}" y="{H-14}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" fill="#64748B">'
        "Verified suite: 9 new direct world records (q = 17..41, up to n = 82, k = 1,681) + 5 prior v1.0.0 orders + q = 3 companion (3,895,752 pairs)."
        "</text>"
    )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">\n'
        + "\n".join(els)
        + "\n</svg>\n"
    )
    return svg, W, H


def build_fig2_svg(q: int = 17) -> tuple[str, int, int]:
    """Build Figure 2: Multi-panel algebraic anatomy of the base-field Quartic Reflection at q = 17."""
    F = FiniteField(q)
    a, x, dirs, meta = quartic_reflection(F)
    b = verify_algebraic_criteria(F, a, x, dirs)
    seed_mat, _ = build_seed_square(F, a, x, dirs)

    W, H = 1680, 680
    els: list[str] = []

    def add(s: str) -> None:
        els.append(s)

    add(f'<rect x="0" y="0" width="{W}" height="{H}" fill="#FFFFFF"/>')

    add(
        f'<text x="{W/2:.1f}" y="36" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="20.5" font-weight="700" fill="#111827">'
        f"Algebraic Anatomy of Base-Field Quartic Reflection at q = {q} (n = {2*q}, k = {q*q})"
        "</text>"
    )
    add(
        f'<text x="{W/2:.1f}" y="58" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12.5" fill="#475569">'
        f"Anisotropic norm N(x,y) = x^2 + {meta['c']}xy + {meta['d']}y^2 over F_{q}, "
        f"i_0 = d^((q-1)/4) = {meta['i0']}, swapped pair (t, -t) = ({meta['t_idx']}, {meta['neg_t_idx']}), "
        f"(A, B) = ({meta['A']}, {meta['B']}), A^2 + B^2 = {q}"
        "</text>"
    )

    # =========================================================================
    # PANEL A (Left): 2q x 2q Binary Seed Square (4 blocks U_0, V_0, V_1, U_1)
    # =========================================================================
    n = 2 * q
    cell = 12.2
    grid_sz = n * cell
    gx0 = 78.0
    gy0 = 135.0

    add(
        f'<text x="{gx0 + grid_sz/2:.1f}" y="94" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="14.5" font-weight="700" fill="#1F2937">'
        f"A. {n} x {n} Binary Seed Square (4 Blocks)"
        "</text>"
    )

    half = q * cell
    add(
        f'<text x="{gx0 + half/2:.1f}" y="{gy0 - 12:.1f}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="700" fill="#1D4ED8">'
        f"c_0 = {dirs[2]} (U_0 / V_1)"
        "</text>"
    )
    add(
        f'<text x="{gx0 + half + half/2:.1f}" y="{gy0 - 12:.1f}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="700" fill="#0D9488">'
        f"c_1 = {dirs[3]} (V_0 / U_1)"
        "</text>"
    )
    add(
        f'<text x="{gx0 - 14:.1f}" y="{gy0 + half/2:.1f}" text-anchor="middle" '
        f'transform="rotate(-90 {gx0 - 14:.1f} {gy0 + half/2:.1f})" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="700" fill="#1D4ED8">'
        f"r_0 = {dirs[0]} (U_0 | V_0)"
        "</text>"
    )
    add(
        f'<text x="{gx0 - 14:.1f}" y="{gy0 + half + half/2:.1f}" text-anchor="middle" '
        f'transform="rotate(-90 {gx0 - 14:.1f} {gy0 + half + half/2:.1f})" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="700" fill="#7C3AED">'
        "r_1 = inf (V_1 | U_1)"
        "</text>"
    )

    add(f'<rect x="{gx0}" y="{gy0}" width="{grid_sz:.2f}" height="{grid_sz:.2f}" fill="#F8FAFC"/>')
    for r_i in range(n):
        for c_i in range(n):
            if seed_mat[r_i][c_i] == 1:
                x_c = gx0 + c_i * cell
                y_c = gy0 + r_i * cell
                bi, bj = r_i // q, c_i // q
                fill_col = {
                    (0, 0): "#1E3A8A",
                    (0, 1): "#0F766E",
                    (1, 0): "#6D28D9",
                    (1, 1): "#B45309",
                }[(bi, bj)]
                add(
                    f'<rect x="{x_c:.2f}" y="{y_c:.2f}" width="{cell-0.55:.2f}" height="{cell-0.55:.2f}" '
                    f'fill="{fill_col}"/>'
                )

    add(
        f'<rect x="{gx0}" y="{gy0}" width="{grid_sz:.2f}" height="{grid_sz:.2f}" '
        'fill="none" stroke="#1E293B" stroke-width="1.8"/>'
    )
    add(
        f'<line x1="{gx0 + half:.2f}" y1="{gy0}" x2="{gx0 + half:.2f}" y2="{gy0 + grid_sz:.2f}" '
        'stroke="#DC2626" stroke-width="2.2"/>'
    )
    add(
        f'<line x1="{gx0}" y1="{gy0 + half:.2f}" x2="{gx0 + grid_sz:.2f}" y2="{gy0 + half:.2f}" '
        'stroke="#DC2626" stroke-width="2.2"/>'
    )

    leg_y = gy0 + grid_sz + 24
    blk_tags = [
        ("#1E3A8A", "U_0"),
        ("#0F766E", "V_0"),
        ("#6D28D9", "V_1"),
        ("#B45309", "U_1"),
    ]
    for idx_b, (col, name) in enumerate(blk_tags):
        bx = gx0 + 26 + idx_b * 96
        add(f'<rect x="{bx}" y="{leg_y-10}" width="12" height="12" rx="2" fill="{col}"/>')
        add(
            f'<text x="{bx+17}" y="{leg_y}" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="600" fill="#1F2937">'
            f"{name} = 1</text>"
        )
    add(
        f'<text x="{gx0 + grid_sz/2:.1f}" y="{leg_y + 24}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" fill="#475569">'
        f"Every row &amp; col sums to {q}; {q*q} translates yield {(q*q)*(q*q-1)//2:,} pairs"
        "</text>"
    )

    # =========================================================================
    # PANEL B (Middle): PG(1, 17) Reflection Orbits & 8 (j, k, h) Sign Cells
    # =========================================================================
    px0, px1 = 550.0, 1085.0
    pmidx = (px0 + px1) / 2.0

    add(
        f'<text x="{pmidx:.1f}" y="94" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="14.5" font-weight="700" fill="#1F2937">'
        f"B. PG(1, {q}) 2-Color Reflection &amp; 8 (j, k, h) Cells"
        "</text>"
    )

    b1_y0, b1_h = 112.0, 224.0
    add(
        f'<rect x="{px0}" y="{b1_y0}" width="{px1-px0}" height="{b1_h}" rx="6" '
        'fill="#FAFBFC" stroke="#CBD5E1" stroke-width="1.1"/>'
    )
    add(
        f'<text x="{pmidx:.1f}" y="{b1_y0+20}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="700" fill="#334155">'
        "Involution T(x, y) = (x, -y) on the 18 Projective Directions"
        "</text>"
    )

    orig_dec = meta["orig_dec"]
    t_idx = meta["t_idx"]
    neg_t_idx = meta["neg_t_idx"]

    col_xs = [px0 + 42 + i * 50.5 for i in range(10)]
    y_top = b1_y0 + 78
    y_bot = b1_y0 + 162

    def color_hex(col_bit: int) -> str:
        return "#2563EB" if col_bit == 0 else "#EA580C"

    fixed_nodes = [(0, "0", col_xs[0], y_top), (q, "inf", col_xs[0], y_bot)]
    add(
        f'<rect x="{col_xs[0]-26:.1f}" y="{y_top-30:.1f}" width="52" height="{(y_bot-y_top)+62:.1f}" rx="6" '
        'fill="#FEF2F2" stroke="#DC2626" stroke-width="1.2" stroke-dasharray="3,2"/>'
    )
    add(
        f'<text x="{col_xs[0]:.1f}" y="{y_top-36:.1f}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="10" font-weight="700" fill="#B91C1C">'
        "Fixed"
        "</text>"
    )
    for d_i, lbl, nx, ny in fixed_nodes:
        cbit, _ = orig_dec[d_i]
        add(f'<circle cx="{nx:.1f}" cy="{ny:.1f}" r="15" fill="{color_hex(cbit)}" stroke="#1E293B" stroke-width="1.4"/>')
        add(
            f'<text x="{nx:.1f}" y="{ny+4:.1f}" text-anchor="middle" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#FFFFFF">'
            f"{lbl}</text>"
        )
        add(
            f'<text x="{nx:.1f}" y="{ny+27:.1f}" text-anchor="middle" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="9.5" fill="#475569">'
            f"c={cbit}, h=-1</text>"
        )

    for pair_i in range(1, (q + 1) // 2):
        nx = col_xs[pair_i + 1]
        u_pt = pair_i
        v_pt = q - pair_i
        cu, _ = orig_dec[u_pt]
        cv, _ = orig_dec[v_pt]
        is_swapped_choice = (u_pt == t_idx or v_pt == t_idx)
        is_diff_color = (cu != cv)

        if is_swapped_choice:
            add(
                f'<rect x="{nx-22:.1f}" y="{y_top-30:.1f}" width="44" height="{(y_bot-y_top)+62:.1f}" rx="6" '
                'fill="#ECFDF5" stroke="#059669" stroke-width="1.8"/>'
            )
            add(
                f'<text x="{nx:.1f}" y="{y_top-36:.1f}" text-anchor="middle" '
                'font-family="Helvetica Neue, Arial, sans-serif" font-size="10" font-weight="700" fill="#047857">'
                "t, -t"
                "</text>"
            )

        conn_col = "#059669" if is_swapped_choice else ("#7C3AED" if is_diff_color else "#94A3B8")
        conn_w = "2.2" if is_swapped_choice else ("1.7" if is_diff_color else "1.2")
        add(
            f'<line x1="{nx:.1f}" y1="{y_top+15:.1f}" x2="{nx:.1f}" y2="{y_bot-15:.1f}" '
            f'stroke="{conn_col}" stroke-width="{conn_w}"/>'
        )
        if is_diff_color:
            halo_col = "#ECFDF5" if is_swapped_choice else "#FAFBFC"
            add(
                f'<text x="{nx:.1f}" y="{(y_top+y_bot)/2+3.5:.1f}" text-anchor="middle" '
                f'font-family="Helvetica Neue, Arial, sans-serif" font-size="9" font-weight="700" '
                f'fill="{conn_col}" stroke="{halo_col}" stroke-width="3.2" paint-order="stroke">'
                "swap</text>"
            )

        add(f'<circle cx="{nx:.1f}" cy="{y_top:.1f}" r="14.5" fill="{color_hex(cu)}" stroke="#FFFFFF" stroke-width="1.2"/>')
        add(
            f'<text x="{nx:.1f}" y="{y_top+4:.1f}" text-anchor="middle" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#FFFFFF">'
            f"{u_pt}</text>"
        )
        add(f'<circle cx="{nx:.1f}" cy="{y_bot:.1f}" r="14.5" fill="{color_hex(cv)}" stroke="#FFFFFF" stroke-width="1.2"/>')
        add(
            f'<text x="{nx:.1f}" y="{y_bot+4:.1f}" text-anchor="middle" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#FFFFFF">'
            f"{v_pt}</text>"
        )

    b1_fy = b1_y0 + b1_h - 14
    add(f'<circle cx="{px0+22}" cy="{b1_fy-4}" r="5.5" fill="#2563EB"/>')
    add(
        f'<text x="{px0+32}" y="{b1_fy}" font-family="Helvetica Neue, Arial, sans-serif" font-size="10.5" fill="#334155">'
        "Color 0 (9 pts)</text>"
    )
    add(f'<circle cx="{px0+136}" cy="{b1_fy-4}" r="5.5" fill="#EA580C"/>')
    add(
        f'<text x="{px0+146}" y="{b1_fy}" font-family="Helvetica Neue, Arial, sans-serif" font-size="10.5" fill="#334155">'
        "Color 1 (9 pts)</text>"
    )
    add(f'<rect x="{px0+255}" y="{b1_fy-10}" width="11" height="11" rx="2" fill="#ECFDF5" stroke="#059669" stroke-width="1.5"/>')
    add(
        f'<text x="{px0+272}" y="{b1_fy}" font-family="Helvetica Neue, Arial, sans-serif" font-size="10.5" fill="#047857">'
        f"Chosen swapped pair ({t_idx}, {neg_t_idx})</text>"
    )

    b2_y0, b2_h = 352.0, 265.0
    add(
        f'<rect x="{px0}" y="{b2_y0}" width="{px1-px0}" height="{b2_h}" rx="6" '
        'fill="#FAFBFC" stroke="#CBD5E1" stroke-width="1.1"/>'
    )
    add(
        f'<text x="{pmidx:.1f}" y="{b2_y0+22}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="700" fill="#334155">'
        f"8 Sign-Balancing Cells (j, k, h) with diag = ({meta['diag'][0]:+d}, {meta['diag'][1]:+d})"
        "</text>"
    )

    groups = meta["groups"]
    diag = meta["diag"]
    headers = ["Cell (j, k)", "h = +1: N | target S | +1s", "h = -1: N | target S | +1s"]
    col_x_t = [px0 + 18, px0 + 128, px0 + 332]
    ty = b2_y0 + 46
    for cx_h, h_txt in zip(col_x_t, headers):
        add(
            f'<text x="{cx_h}" y="{ty}" font-family="Helvetica Neue, Arial, sans-serif" '
            'font-size="11" font-weight="700" fill="#475569">'
            f"{h_txt}</text>"
        )
    add(f'<line x1="{px0+12}" y1="{ty+7}" x2="{px1-12}" y2="{ty+7}" stroke="#CBD5E1" stroke-width="1.1"/>')

    cell_order = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for r_idx, (jj, kk) in enumerate(cell_order):
        ry = ty + 34 + r_idx * 42
        bg_row = "#F1F5F9" if r_idx % 2 == 1 else "#FFFFFF"
        add(
            f'<rect x="{px0+12}" y="{ry-20}" width="{px1-px0-24}" height="34" rx="4" '
            f'fill="{bg_row}" stroke="#E2E8F0" stroke-width="0.8"/>'
        )
        tag = "diag" if jj == kk else "swap"
        add(
            f'<text x="{col_x_t[0]+4}" y="{ry+1}" font-family="Helvetica Neue, Arial, sans-serif" '
            'font-size="11.5" font-weight="700" fill="#1E293B">'
            f"({jj}, {kk}) [{tag}]</text>"
        )
        for c_i, hh in enumerate([1, -1]):
            subset = groups[(jj, kk, hh)]
            N = len(subset)
            if jj == kk:
                S = diag[jj] if hh == -1 else 0
            elif hh == 1:
                S = 1 + (diag[kk] - diag[jj]) // 2
            else:
                S = -(diag[jj] + diag[kk]) // 2
            n_pos = (N + S) // 2
            pill_col = "#DBEAFE" if jj == kk else "#DCFCE7"
            txt_col = "#1E40AF" if jj == kk else "#166534"
            bx_p = col_x_t[c_i + 1]
            add(f'<rect x="{bx_p}" y="{ry-15}" width="184" height="24" rx="4" fill="{pill_col}"/>')
            s_fmt = "0" if S == 0 else f"{S:+d}"
            add(
                f'<text x="{bx_p+92}" y="{ry+1}" text-anchor="middle" '
                f'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" font-weight="600" fill="{txt_col}">'
                f"N={N}, S={s_fmt}, #(+1)={n_pos}</text>"
            )

    add(
        f'<text x="{pmidx:.1f}" y="{b2_y0 + b2_h - 12}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="10.8" font-weight="600" fill="#0F766E">'
        "Every cell obeys |S| &lt;= N, (N + S) even; all 4 block totals sum(a_h) = +1"
        "</text>"
    )

    # =========================================================================
    # PANEL C (Right): Directional Energy b_{h,j}^2 = 2q & Zero Cross-Term
    # =========================================================================
    cx0, cy0, cx1, cy1 = 1150.0, 128.0, 1642.0, 425.0
    cmidx = (cx0 + cx1) / 2.0

    add(
        f'<text x="{cmidx:.1f}" y="94" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="14.5" font-weight="700" fill="#1F2937">'
        f"C. Directional Energy = 2q = {2*q} &amp; Zero Cross-Term"
        "</text>"
    )

    add(
        f'<rect x="{cx0}" y="{cy0}" width="{cx1-cx0}" height="{cy1-cy0}" '
        'fill="#FAFBFC" stroke="#CBD5E1" stroke-width="1.1"/>'
    )
    ymax_c = 40.0

    def px_c(j_idx: int) -> float:
        return cx0 + (j_idx + 0.6) / (q + 1 + 0.2) * (cx1 - cx0)

    def py_c(val: float) -> float:
        return cy1 - (val / ymax_c) * (cy1 - cy0)

    for yv in [0, 10, 20, 30, 34, 40]:
        y = py_c(yv)
        is_target = (yv == 2 * q)
        stroke_col = "#DC2626" if is_target else "#E2E8F0"
        stroke_w = "1.6" if is_target else "1.0"
        dash = ' stroke-dasharray="5,3"' if is_target else ""
        add(f'<line x1="{cx0}" y1="{y:.2f}" x2="{cx1}" y2="{y:.2f}" stroke="{stroke_col}" stroke-width="{stroke_w}"{dash}/>')
        add(f'<line x1="{cx0-5}" y1="{y:.2f}" x2="{cx0}" y2="{y:.2f}" stroke="#334155" stroke-width="1.1"/>')
        lbl_col = "#DC2626" if is_target else "#334155"
        fw = "700" if is_target else "400"
        add(
            f'<text x="{cx0-9}" y="{y+4:.2f}" text-anchor="end" '
            f'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" font-weight="{fw}" fill="{lbl_col}">'
            f"{yv}</text>"
        )

    add(
        f'<text x="{cx0-36:.1f}" y="{(cy0+cy1)/2:.1f}" text-anchor="middle" '
        f'transform="rotate(-90 {cx0-36:.1f} {(cy0+cy1)/2:.1f})" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="600" fill="#1F2937">'
        "Sum_h b_{h,j}^2"
        "</text>"
    )

    blk_cols = ["#1E3A8A", "#0F766E", "#6D28D9", "#D97706"]
    blk_names = ["b_{U0}^2", "b_{V0}^2", "b_{V1}^2", "b_{U1}^2"]
    bw = 18.0
    matched_tags = {dirs[0]: "r0", dirs[1]: "r1", dirs[2]: "c0", dirs[3]: "c1"}

    for j_idx in range(q + 1):
        bx = px_c(j_idx) - bw / 2
        cum = 0.0
        for h_i in range(4):
            val = b[h_i][j_idx] ** 2
            if val > 0:
                y_top_b = py_c(cum + val)
                y_bot_b = py_c(cum)
                add(
                    f'<rect x="{bx:.2f}" y="{y_top_b:.2f}" width="{bw:.2f}" height="{y_bot_b - y_top_b:.2f}" '
                    f'fill="{blk_cols[h_i]}" stroke="#FFFFFF" stroke-width="0.6"/>'
                )
                cum += val
        assert int(cum) == 2 * q
        if j_idx in matched_tags:
            add(
                f'<text x="{px_c(j_idx):.2f}" y="{py_c(2*q) - 8:.2f}" text-anchor="middle" '
                'font-family="Helvetica Neue, Arial, sans-serif" font-size="10" font-weight="700" fill="#DC2626">'
                f"{matched_tags[j_idx]}</text>"
            )

    for idx_b, (col, nm) in enumerate(zip(blk_cols, blk_names)):
        lx_c = cx0 + 20 + idx_b * 116
        ly_c = cy0 - 11
        add(f'<rect x="{lx_c}" y="{ly_c-9}" width="11" height="10" rx="1.5" fill="{col}"/>')
        add(
            f'<text x="{lx_c+15}" y="{ly_c}" font-family="Helvetica Neue, Arial, sans-serif" '
            'font-size="10.8" font-weight="600" fill="#334155">'
            f"{nm}</text>"
        )

    add(f'<line x1="{cx0}" y1="{cy0}" x2="{cx0}" y2="{cy1}" stroke="#334155" stroke-width="1.3"/>')
    add(f'<line x1="{cx0}" y1="{cy1}" x2="{cx1}" y2="{cy1}" stroke="#334155" stroke-width="1.3"/>')

    cy2, cy3 = 468.0, 598.0
    add(
        f'<rect x="{cx0}" y="{cy2}" width="{cx1-cx0}" height="{cy3-cy2}" '
        'fill="#FAFBFC" stroke="#CBD5E1" stroke-width="1.1"/>'
    )
    add(
        f'<text x="{cmidx:.1f}" y="{cy2-10}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#334155">'
        "Pointwise Cross-Term Contributions a_{h,j} b_{h,j} (Exact Net Sum = 0 Everywhere)"
        "</text>"
    )

    y_mid = (cy2 + cy3) / 2.0
    ab_max = max(abs(a[h][j] * b[h][j]) for h in range(4) for j in range(q + 1)) + 0.6

    def py_ab(val: float) -> float:
        return y_mid - (val / ab_max) * ((cy3 - cy2) / 2.0 - 8.0)

    add(f'<line x1="{cx0}" y1="{y_mid:.2f}" x2="{cx1}" y2="{y_mid:.2f}" stroke="#0F172A" stroke-width="1.3"/>')
    for tick_v in [-1, 0, 1]:
        yt = py_ab(tick_v)
        t_lbl = "0" if tick_v == 0 else f"{tick_v:+d}"
        add(f'<line x1="{cx0-5}" y1="{yt:.2f}" x2="{cx0}" y2="{yt:.2f}" stroke="#334155" stroke-width="1.1"/>')
        add(
            f'<text x="{cx0-9}" y="{yt+3.8:.2f}" text-anchor="end" '
            'font-family="Helvetica Neue, Arial, sans-serif" font-size="10.5" fill="#334155">'
            f"{t_lbl}</text>"
        )

    for j_idx in range(q + 1):
        pos_h = [h for h in range(4) if a[h][j_idx] * b[h][j_idx] > 0]
        neg_h = [h for h in range(4) if a[h][j_idx] * b[h][j_idx] < 0]
        net_sum = sum(a[h][j_idx] * b[h][j_idx] for h in range(4))
        assert net_sum == 0

        xc = px_c(j_idx)
        for h in pos_h:
            v = a[h][j_idx] * b[h][j_idx]
            add(
                f'<rect x="{xc-bw/2:.2f}" y="{py_ab(v):.2f}" width="{bw:.2f}" height="{y_mid - py_ab(v):.2f}" '
                f'fill="{blk_cols[h]}" fill-opacity="0.82"/>'
            )
        for h in neg_h:
            v = a[h][j_idx] * b[h][j_idx]
            add(
                f'<rect x="{xc-bw/2:.2f}" y="{y_mid:.2f}" width="{bw:.2f}" height="{py_ab(v) - y_mid:.2f}" '
                f'fill="{blk_cols[h]}" fill-opacity="0.82"/>'
            )
        add(f'<circle cx="{xc:.2f}" cy="{y_mid:.2f}" r="3.0" fill="#10B981" stroke="#FFFFFF" stroke-width="0.9"/>')

        lbl = "inf" if j_idx == q else str(j_idx)
        lbl_col = "#DC2626" if j_idx in matched_tags else "#334155"
        fw = "700" if j_idx in matched_tags else "500"
        add(
            f'<text x="{xc:.2f}" y="{cy3+16:.2f}" text-anchor="middle" '
            f'font-family="Helvetica Neue, Arial, sans-serif" font-size="10.2" font-weight="{fw}" fill="{lbl_col}">'
            f"{lbl}</text>"
        )

    add(
        f'<text x="{cmidx:.1f}" y="{cy3+36:.1f}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="12" font-weight="600" fill="#1F2937">'
        f"Projective Line Index j in PG(1, {q}) (red: matched margin directions)"
        "</text>"
    )
    add(
        f'<text x="{cx0-36:.1f}" y="{y_mid:.1f}" text-anchor="middle" '
        f'transform="rotate(-90 {cx0-36:.1f} {y_mid:.1f})" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11.5" font-weight="600" fill="#1F2937">'
        "a_{h,j} b_{h,j}"
        "</text>"
    )

    add(f'<line x1="{cx0}" y1="{cy2}" x2="{cx0}" y2="{cy3}" stroke="#334155" stroke-width="1.3"/>')
    add(f'<line x1="{cx0}" y1="{cy3}" x2="{cx1}" y2="{cy3}" stroke="#334155" stroke-width="1.3"/>')

    add(
        f'<text x="{W/2:.1f}" y="{H-14}" text-anchor="middle" '
        'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" fill="#64748B">'
        "Computed deterministically over F_17 alone (no extension field F_289, no primitive roots)."
        "</text>"
    )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">\n'
        + "\n".join(els)
        + "\n</svg>\n"
    )
    return svg, W, H


def main() -> None:
    fig_dir = Path(__file__).resolve().parent
    fig_dir.mkdir(parents=True, exist_ok=True)

    svg1, w1, h1 = build_fig1_svg()
    out1 = fig_dir / "fig1_mofs_landscape.png"
    render_svg_to_png(svg1, out1, w1, h1, scale=1.5, dpi=300)
    print(f"Wrote {out1} ({out1.stat().st_size:,} bytes, {int(w1*1.5)}x{int(h1*1.5)} px @ 300 DPI)")

    svg2, w2, h2 = build_fig2_svg(q=17)
    out2 = fig_dir / "fig2_quartic_reflection_anatomy.png"
    render_svg_to_png(svg2, out2, w2, h2, scale=1.5, dpi=300)
    print(f"Wrote {out2} ({out2.stat().st_size:,} bytes, {int(w2*1.5)}x{int(h2*1.5)} px @ 300 DPI)")


if __name__ == "__main__":
    main()
