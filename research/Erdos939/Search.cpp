// Exhaustive search for primitive 4-full solutions a + b = c up to a bound on c.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Number = std::uint64_t;
constexpr Number MODULUS = 16 * 81;

std::vector<unsigned> primes_to_fourth_root(Number limit) {
    unsigned bound = 0;
    while (Number(bound + 1) * (bound + 1) * (bound + 1) * (bound + 1) <= limit)
        ++bound;
    std::vector<bool> composite(bound + 1);
    std::vector<unsigned> primes;
    for (unsigned n = 2; n <= bound; ++n) {
        if (composite[n]) continue;
        primes.push_back(n);
        for (unsigned m = n + n; m <= bound; m += n) composite[m] = true;
    }
    return primes;
}

void enumerate(Number limit, Number value, std::size_t start,
               const std::vector<unsigned>& primes, std::vector<Number>& numbers) {
    numbers.push_back(value);
    const Number quotient = limit / value;
    for (std::size_t i = start; i < primes.size(); ++i) {
        const Number p = primes[i];
        Number power = p * p * p * p;
        if (power > quotient) break;
        while (true) {
            enumerate(limit, value * power, i + 1, primes, numbers);
            if (power > quotient / p) break;
            power *= p;
        }
    }
}

class Membership {
public:
    explicit Membership(const std::vector<Number>& numbers) {
        while ((Number(1) << log_size) < 4 * numbers.size()) ++log_size;
        mask = (Number(1) << log_size) - 1;
        table.resize(mask + 1);
        for (const Number n : numbers) {
            Number i = hash(n);
            while (table[i] != 0) i = (i + 1) & mask;
            table[i] = n;
        }
    }

    bool contains(Number n) const {
        Number i = hash(n);
        while (table[i] != 0) {
            if (table[i] == n) return true;
            i = (i + 1) & mask;
        }
        return false;
    }

private:
    unsigned log_size = 1;
    Number mask;
    std::vector<Number> table;
    Number hash(Number n) const { return (n * 11400714819323198485ULL) >> (64 - log_size); }
};

bool possible_residue(Number r) {
    return (r % 2 != 0 || r % 16 == 0) && (r % 3 != 0 || r % 81 == 0);
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: search upper_bound_on_c\n";
        return 2;
    }
    const Number limit = std::stoull(argv[1]);
    if (limit == 0 || limit > (Number(1) << 63)) {
        std::cerr << "Use a positive bound no larger than 2^63.\n";
        return 2;
    }
    const auto primes = primes_to_fourth_root(limit);
    std::vector<Number> numbers;
    enumerate(limit, 1, 0, primes, numbers);
    std::sort(numbers.begin(), numbers.end());
    std::cerr << "Enumerated " << numbers.size() << " 4-full numbers through " << limit << '\n';
    std::array<std::vector<Number>, MODULUS> classes;
    for (const Number n : numbers) classes[n % MODULUS].push_back(n);

    std::array<std::vector<Number>, MODULUS> compatible_classes;
    for (Number c = 0; c < MODULUS; ++c) {
        for (Number a = 0; a < MODULUS; ++a) {
            // For odd c choose the unique even summand. For even c both
            // summands must be odd because the pair is coprime.
            if ((a & 1) == (c & 1) || classes[a].empty()) continue;
            const Number b = (c + MODULUS - a) % MODULUS;
            if (possible_residue(b) && !classes[b].empty())
                compatible_classes[c].push_back(a);
        }
    }

    const Membership all(numbers);
    Number pairs = 0;
    Number hits = 0;
    for (const Number c : numbers) {
        const Number upper = c % 2 == 0 ? c / 2 + 1 : c;
        for (const Number r : compatible_classes[c % MODULUS]) {
            for (const Number a : classes[r]) {
                if (a >= upper) break;
                ++pairs;
                const Number b = c - a;
                if (all.contains(b) && std::gcd(a, b) == 1) {
                    std::cout << a << " + " << b << " = " << c << '\n';
                    ++hits;
                }
            }
        }
    }
    std::cout << "bound=" << limit << " full_numbers=" << numbers.size()
              << " checked_pairs=" << pairs << " hits=" << hits << '\n';
}
