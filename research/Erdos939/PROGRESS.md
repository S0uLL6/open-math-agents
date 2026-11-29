# Erdős 939, step R1.H1

The exact target `Erdos939.erdos_939.R1.H1` asks for positive coprime integers `a,b` such that `a`, `b`, and `a+b` are all 4-full. The case of two summands remains open in the sources checked. The known exponent-five examples involve three summands, and the known primitive triples use exponent three. The ABC argument gives conditional finiteness.

- [Problem statement and discussion](https://www.erdosproblems.com/forum/thread/939)
- [Walsh, *A question of Erdős on 3-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture*](https://arxiv.org/abs/2404.03970)
- [Earlier computational report through max(a,b) ≤ 10^16](https://erdosproblemaday.com/report/939)

## Bounded computation

`Search.cpp` independently enumerates the positive 4-full integers up to a given bound on the sum. For each prime $p$ through the fourth root of the bound the recursion selects either exponent zero or one exponent at least four, keeping selected primes strictly increasing. Each admissible exponent vector is visited once by unique factorization. Quotient checks precede multiplication, so admissible products lie within the supplied bound.

For every 4-full candidate $c$ through the bound, the code chooses the even summand when $c$ is odd. When $c$ is even, coprimality forces both summands to be odd and the code chooses a summand at most $c/2$. Residue buckets modulo $16\cdot81$ enforce the restrictions from 2 and 3 on the other summand. The final tests are exact hash-table membership for $c-a$ and `std::gcd(a,c-a)==1`.

| Bound on $c$ | Positive 4-full values | Tested residue-compatible pairs | Primitive solutions |
|---:|---:|---:|---:|
| $10^6$ | 117 | 773 | 0 |
| $10^{18}$ | 246,653 | 9,575,269,219 | 0 |
| $2^{63}$ | 439,776 | 30,376,258,343 | 0 |

The $10^{18}$ run took 48.5 seconds on one CPU and was independently reproduced. The $2^{63}$ run took 5 minutes and 28 seconds of wall time on one CPU. That sum bound implies that any solution has $\max(a,b)>2^{62}$. It also checks cases with an even sum. An independent direct prime-divisibility sieve and unfiltered pair search verified the count of 117 and zero hits through $10^6$. The table reports C++ results over finite ranges.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic Search.cpp -o search
./search 1000000000000000000
./search 9223372036854775808
```

## Arithmetic checkpoint

Set $D=\operatorname{rad}(ab(a+b))$ and $c=a+b$. When $a,b>0$ are coprime, the three 4-full conditions are equivalent to the single divisibility test $D^4\mid abc$. The sum constraint then gives $4D^4\le c^3$. If a separate explicit ABC inequality $c^4\le K D^5$ holds for the triple, the two bounds imply $1024c\le K^4$. The current blocker is exhibiting a primitive 4-full sum beyond the search range, or deriving an unconditional exclusion for all larger sums.

`PrimitiveFull.lean` imports the pinned `Nat.Full` definition and checks the equivalence, the two bounds, and the parity and congruence filters. The audit in `primitive-verified.log` lists only `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with one worker and a 4-GiB address-space limit.
