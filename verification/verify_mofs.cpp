// Standalone exact C++20 verifier for balanced binary MOFS F(n; n/2, n/2).
// Verifies alphabet {'0','1'}, exact row/column balance (n/2 zeros and n/2 ones),
// pairwise distinctness, and exact joint pair counts (00, 01, 10, 11) == n^2 / 4
// across all k*(k-1)/2 unordered pairs using 64-bit bitset popcount.
//
// Compile:
//   clang++ -std=c++20 -O3 -Wall -Wextra -Werror verification/verify_mofs.cpp -o verify_mofs
// Usage:
//   ./verify_mofs <witness_path> <n> <k>
//   ./verify_mofs --suite <witness_dir>

#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {

struct VerifyResult {
    bool ok = false;
    size_t pairs_checked = 0;
    size_t target = 0;
    std::string error;
};

VerifyResult verify_file(const std::string& path, size_t n, size_t k) {
    VerifyResult res;
    if (n < 2 || (n % 2) != 0 || k < 1) {
        res.error = "invalid parameters (require even n >= 2 and k >= 1)";
        return res;
    }
    const size_t lam = n / 2;
    const size_t cells = n * n;
    const size_t target = lam * lam;
    const size_t words = (cells + 63) / 64;
    const uint64_t last_mask = (cells % 64 == 0) ? ~uint64_t{0} : ((uint64_t{1} << (cells % 64)) - 1);

    std::ifstream in(path, std::ios::binary);
    if (!in) {
        res.error = "cannot open file: " + path;
        return res;
    }

    std::vector<std::string> lines;
    lines.reserve(n * k + 1);
    std::string line;
    while (std::getline(in, line)) {
        if (!line.empty() && line.back() == '\r') {
            line.pop_back();
        }
        lines.push_back(std::move(line));
    }
    if (lines.size() != n * k) {
        res.error = "expected " + std::to_string(n * k) + " lines, got " + std::to_string(lines.size());
        return res;
    }

    std::vector<uint64_t> bits(k * words, 0);

    for (size_t idx = 0; idx < k; ++idx) {
        std::vector<size_t> col_ones(n, 0);
        uint64_t* dst = &bits[idx * words];
        for (size_t r = 0; r < n; ++r) {
            const std::string& row = lines[idx * n + r];
            if (row.size() != n) {
                res.error = "square " + std::to_string(idx) + " row " + std::to_string(r) +
                            " bad width " + std::to_string(row.size());
                return res;
            }
            size_t row_ones = 0;
            size_t row_zeros = 0;
            for (size_t c = 0; c < n; ++c) {
                const char ch = row[c];
                const size_t pos = r * n + c;
                if (ch == '0') {
                    ++row_zeros;
                } else if (ch == '1') {
                    ++row_ones;
                    ++col_ones[c];
                    dst[pos >> 6] |= (uint64_t{1} << (pos & 63));
                } else {
                    res.error = "square " + std::to_string(idx) + " cell (" + std::to_string(r) +
                                "," + std::to_string(c) + ") invalid char";
                    return res;
                }
            }
            if (row_ones != lam || row_zeros != lam) {
                res.error = "square " + std::to_string(idx) + " row " + std::to_string(r) + " unbalanced";
                return res;
            }
        }
        for (size_t c = 0; c < n; ++c) {
            if (col_ones[c] != lam || (n - col_ones[c]) != lam) {
                res.error = "square " + std::to_string(idx) + " col " + std::to_string(c) + " unbalanced";
                return res;
            }
        }
    }

    size_t pairs_checked = 0;
    for (size_t i = 0; i < k; ++i) {
        const uint64_t* a = &bits[i * words];
        for (size_t j = i + 1; j < k; ++j) {
            const uint64_t* b = &bits[j * words];
            size_t c11 = 0;
            size_t c10 = 0;
            size_t c01 = 0;
            size_t c00 = 0;
            bool identical = true;
            for (size_t w = 0; w < words; ++w) {
                const uint64_t mask = (w + 1 == words) ? last_mask : ~uint64_t{0};
                const uint64_t av = a[w];
                const uint64_t bv = b[w];
                if (av != bv) {
                    identical = false;
                }
                const uint64_t nav = (~av) & mask;
                const uint64_t nbv = (~bv) & mask;
                c11 += static_cast<size_t>(std::popcount(av & bv));
                c10 += static_cast<size_t>(std::popcount(av & nbv));
                c01 += static_cast<size_t>(std::popcount(nav & bv));
                c00 += static_cast<size_t>(std::popcount(nav & nbv));
            }
            if (identical) {
                res.error = "duplicate square pair (" + std::to_string(i) + "," + std::to_string(j) + ")";
                return res;
            }
            if (c00 != target || c01 != target || c10 != target || c11 != target) {
                res.error = "pair (" + std::to_string(i) + "," + std::to_string(j) + ") counts [" +
                            std::to_string(c00) + "," + std::to_string(c01) + "," +
                            std::to_string(c10) + "," + std::to_string(c11) +
                            "] expected " + std::to_string(target);
                return res;
            }
            ++pairs_checked;
        }
    }

    res.ok = true;
    res.pairs_checked = pairs_checked;
    res.target = target;
    return res;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "--suite") {
        const std::filesystem::path dir(argv[2]);
        constexpr std::array<size_t, 15> orders = {
            3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31, 37, 41
        };
        size_t total_pairs = 0;
        for (size_t q : orders) {
            const size_t n = 2 * q;
            const size_t k = q * q;
            const std::filesystem::path fpath =
                dir / ("mofs_q" + std::to_string(q) + "_n" + std::to_string(n) + "_k" + std::to_string(k) + ".txt");
            const VerifyResult r = verify_file(fpath.string(), n, k);
            if (!r.ok) {
                std::cerr << "REJECT q=" << q << ": " << r.error << "\n";
                return 1;
            }
            total_pairs += r.pairs_checked;
            std::cout << "PASS q=" << q << " n=" << n << " k=" << k
                      << " pairs=" << r.pairs_checked << " each=" << r.target << "\n";
        }
        std::cout << "SUITE PASS: 15/15 witnesses verified, total_pairs=" << total_pairs << "\n";
        return 0;
    }

    if (argc != 4) {
        std::cerr << "Usage:\n"
                  << "  verify_mofs <witness_path> <n> <k>\n"
                  << "  verify_mofs --suite <witness_dir>\n";
        return 2;
    }

    const std::string path = argv[1];
    const long long n_ll = std::stoll(argv[2]);
    const long long k_ll = std::stoll(argv[3]);
    if (n_ll < 2 || (n_ll % 2) != 0 || k_ll < 1) {
        std::cerr << "REJECT invalid parameters\n";
        return 1;
    }

    const size_t n = static_cast<size_t>(n_ll);
    const size_t k = static_cast<size_t>(k_ll);
    const VerifyResult r = verify_file(path, n, k);
    if (!r.ok) {
        std::cerr << "REJECT " << r.error << "\n";
        return 1;
    }
    std::cout << "PASS n=" << n << " q=" << (n / 2) << " k=" << k
              << " lines=" << (2 * k * n) << " pairs=" << r.pairs_checked
              << " each=" << r.target << "\n";
    return 0;
}
