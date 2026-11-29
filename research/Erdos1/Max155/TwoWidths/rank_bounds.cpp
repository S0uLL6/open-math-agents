// Exact Bell-envelope calculation for the nine-element maximum-155 problem.
// The input is the pinned cube-expansion table extracted by width_bounds.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int largest = 155;
constexpr int slots = 8;
constexpr int cap = 512;
using WidthRow = std::array<int, largest + 1>;
using LowerEnvelope = std::vector<WidthRow>;
using Expansion = std::array<std::vector<int>, slots + 1>;

int layer(const LowerEnvelope& lower, const Expansion& expand, int n, int m, int budget, int slack) {
    int result = cap;
    for (int j = std::max(0, m - (1 << n)); j <= m / 2; ++j) {
        const int i = m - j;
        const int left = std::max(0, expand[n][i] - i);
        const int right = std::max({0, i - j - slack, expand[n][j] - j});
        for (int d = left; d <= budget - right; ++d) {
            result = std::min(result, lower[i][d] + lower[j][budget - d]);
            if (result == 0) {
                return result;
            }
        }
    }
    return result;
}

// An optional text dump is used to construct independent sparse lower certificates.
void dump(std::ostream& output, const LowerEnvelope& table, int residual, int depth) {
    for (int m = 0; m < static_cast<int>(table.size()); ++m) {
        output << residual << ' ' << depth << ' ' << m;
        for (int value : table[m]) {
            output << ' ' << value;
        }
        output << '\n';
    }
}
}

int main(int argc, char** argv) {
    if (argc > 2) {
        std::cerr << "usage: rank_bounds [dense-stage-dump]\n";
        return 2;
    }
    std::ofstream tables;
    if (argc == 2) {
        tables.open(argv[1]);
        if (!tables) {
            return 2;
        }
    }
    Expansion expand;
    for (int n = 0; n <= slots; ++n) {
        expand[n].resize((1 << n) + 1);
        for (int& value : expand[n]) {
            if (!(std::cin >> value) || value < 0 || value > cap) {
                return 2;
            }
        }
    }
    for (int residual = 1; residual <= slots; ++residual) {
        LowerEnvelope lower((1 << residual) + 1);
        for (int m = 0; m < static_cast<int>(lower.size()); ++m) {
            lower[m].fill(std::max(0, expand[residual][m] - m));
        }
        if (tables.is_open()) {
            dump(tables, lower, residual, 0);
        }
        for (int n = residual; n < slots; ++n) {
            LowerEnvelope next((1 << (n + 1)) + 1);
            for (int m = 0; m < static_cast<int>(next.size()); ++m) {
                for (int budget = 0; budget <= largest; ++budget) {
                    next[m][budget] = layer(lower, expand, n, m, budget, 0);
                }
            }
            lower.swap(next);
            if (tables.is_open()) {
                dump(tables, lower, residual, n + 1 - residual);
            }
        }
        for (int width = 143; width <= largest; ++width) {
            int best = 0;
            int first_cut = 0;
            for (int m = 0; m <= cap; ++m) {
                const int value = layer(lower, expand, slots, m, width, largest - width);
                if (value > best) {
                    best = value;
                    first_cut = m;
                }
            }
            std::cout << residual << ',' << width << ',' << best << ',' << first_cut << '\n';
        }
    }
}
