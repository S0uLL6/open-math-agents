# Prime primitive roots in Erdős 985

## 2026-11-29 – finite record

The finite step `Erdos985.erdos_985.R1.H2.R1.H2.R1.H2` asks whether every prime `32768 ≤ p < 100000000` having at least five distinct prime divisors of `p-1` has a prime primitive root at most `223`. Eric Bach's published enumeration covers the whole range. Table 1 gives consecutive records `(73189117, 223)` and `(137568061, 263)` for the least prime primitive root at an odd prime. See [Bach, *Comments on search procedures for primitive roots*](https://doi.org/10.1090/S0025-5718-97-00890-9), *Mathematics of Computation* 66 (1997), 1719–1727, Table 1. The finite assignment was released after identifying this result.

`Record.lean` independently certifies the lower bound of 223 in Lean. The record prime `73189117` belongs to this particular subfamily. Its predecessor has prime factor set `{2,3,7,11,13,677}`. The theorem `record_root` checks that 223 passes each modular generator test and that each smaller prime fails at least one. The universal upper bound above is attributed to Bach's enumeration.

The pinned Lean 4.33.1 kernel checked `record_prime_and_support` and `record_root` with one worker on one CPU and a hard 4 GiB address-space limit. Both depend only on `propext`, `Classical.choice`, and `Quot.sound` according to `#print axioms`.
