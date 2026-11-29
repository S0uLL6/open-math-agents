# Erdős 242, the divisor sieve for 5/p

Registered step [Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1](https://lefttosolve.com/p/Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1). The exact eventual statement remains open.

## First denominator

For each of the four residue classes in the registered statement, the sieve on proper divisors of p+1 is equivalent to requiring every divisor of (p+1)/2 to be 1 modulo 5. This includes composite divisors. See `DivisorSieve.registered_half_sieve` in the namespace `Erdos242Egyptian`.

For a registered prime p≥5, a representation with first denominator x=(p+4)/5 exists exactly when a prime divisor of x is 3 modulo 4. In that case write px=de with d a divisor of x congruent to 3 modulo 4 and put t=(e+1)/4. The three denominators are x, dt, pxt. For necessity, (4y-px)(4z-px)=(px)² gives a positive divisor congruent to 3 modulo 4, hence a prime of this class dividing x. See `least_denominator_iff` in `LeastDenominatorCriterion.lean`.

The outstanding case requires larger x when every prime divisor of (p+4)/5 is 1 modulo 4, together with the original sieve on (p+1)/2. The case is nonempty. For p=421 the smallest denominator 85 fails the criterion, while x=86, y=4023 and z=145656738 do give a representation.

The pinned Lean 4.33.1 kernel checked the seven named statements in the three modules in order, one worker on one CPU with an address-space limit of 4294967296 bytes. Their axiom lists contain propext, Classical.choice and Quot.sound. No claim of a complete solution has been submitted.
