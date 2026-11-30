# Erdős 396 and the common multiplier

## 2026-11-29

The registered step is [the common-multiplier window assertion](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2). It asks for every length parameter r to find a starting point and a positive d such that each of the following r·d integers m divides d·binom(2m,m).

In `MultiplierRemoval.lean`, `weighted_iff_ordinary` proves that this assertion is equivalent to the existence of arbitrarily long blocks with m dividing its own binom(2m,m) throughout. The stronger forward implication `aligned_ordinary_of_weighted` places the block beyond any specified bound, with its right-hand successor a multiple of any given Q. In that block, every prime under a prescribed cutoff occurs in each point's central binomial coefficient with any requested valuation surplus over its valuation in the point.

The argument chooses the end of the short block just before a multiple of d·Q and enough small prime powers. If p divides both a site and d, it divides that site's positive distance from the multiple, which is at most the length of the short block. Kummer's formula supplies the missing factors there. All other primes cancel from the original divisibility.

Independently of the registered assertion, `arbitrarily_large_local_blocks` in `LocalCarries.lean` constructs windows beyond any requested bound where **every** prime below an arbitrary fixed cutoff supplies any requested valuation surplus simultaneously at all sites. A site a distance s before the multiple has a carry at every prescribed modulus p^j ≥ 2s dividing the multiple.

The two files compiled with pinned Lean 4.33.1 and the pinned Mathlib, using one CPU, one Lean thread, and a hard 4 GiB address-space limit. The four exported results checked in the axiom audit use only propext, Classical.choice, and Quot.sound.

**Outstanding lemma.** Prove that for every L there is a length-L window on which no prime above the chosen cutoff has valuation in m greater than in binom(2m,m), while maintaining the local conditions at the smaller primes. The equivalence and the local construction alone do not prove the registered assertion.

### The square-divisor sieve

`SquareSieve.lean` proves an unconditional simultaneous strengthening. For every window length L, cutoff B and desired surplus T, arbitrarily far-out windows have the local valuation surplus at all primes through C = max(B,4L+1). At each site, the valuation of every prime above C is at most one. This covers all prime sizes in the selected windows.

For fixed M>L, the number of t up to N for which some tM−s, 1≤s≤L, is divisible by the square of a prime in (B,B+H] is at most L(⌊N/B⌋+H). A prime not dividing M excludes at most one residue class modulo its square. A larger prime dividing M excludes none. For the sum of the complete periods, the natural-number inequality ⌊N/(b+1)²⌋+⌊N/(b+1)⌋≤⌊N/b⌋ telescopes. Taking N=MR² and H=MR covers every possible prime square and gives good parameters arbitrarily far out.

`SimpleObstructions.lean` proves that on these windows the individual defects m/gcd(m,binom(2m,m)) are squarefree, pairwise coprime, and free of all primes through C. Consequently the least common multiplier is their ordinary product. Nine audited declarations across all four modules have only the standard three axioms.

**Remaining arithmetic obstruction.** On such windows every potential obstruction is a simple prime p>C dividing exactly one site m, such that doubling m causes no base-p carry. Excluding these simple obstructions on a single window of every length would prove the exact step. The sieve controls the repeated primes unconditionally.

### Strict density bound at the length cutoff

`RepeatedDensity.lean` proves an unconditional bound with the cutoff lowered all the way to the window length. For each fixed M>L≥2, fewer than half of all t≤N have any of tM−1,…,tM−L divisible by p² for a prime p>L, for every sufficiently large N. The proof uses only integer inequalities. For odd moduli the doubled reciprocal-square estimate telescopes between adjacent even denominators. The explicit composite 3(b+1), with b the smallest even integer at least L, supplies a strict margin that eventually dominates the square-root error. The theorem `repeated_valuation_density` includes any further test on the site's carrying behavior.

`FiniteCriterion.lean` gives a sufficient condition for the leased assertion involving only simple primes. Choose B≥L, M>L divisible by p^(2L+1) for every prime p≤B, and a bound N. Count the t with L+1<t≤N such that for every site m=tM−s, 1≤s≤L, each prime p>B with v_p(m)=1 divides binom(2m,m). If this count exceeds L(⌊N/B⌋+⌊√(NM)⌋), then a whole ordinary length-L block exists. Achieving that inequality once for every L would prove the exact assertion. All cutoff choices may depend on L. This lower bound on the count of simple-prime successes remains unproved.

The complete six-file chain was rebuilt in dependency order with pinned Lean 4.33.1, a single worker on one CPU, and a hard 4 GiB address-space limit. Thirteen audited declarations have exactly the three standard axioms.

### Prime powers, a common endpoint test, and close prime factors

Write n=a+L for the right endpoint. `weighted_iff_endpoint_tests` in `WindowBands.lean` gives an exact reduction. For p≤2L or p³≤2n the test compares the site's valuation with its central binomial valuation. The **entire remaining range** is tested just by n: for every prime p>2L with p³>2n and n mod p<L, the integer ⌊2n/p²⌋ must be odd. Here n mod p<L detects the unique site visited by p. For that site only the carry across p² remains possible, and the short shift to n preserves the quotient. This excludes every p>√(2n) visiting the window as well as the forbidden alternating intervals below √(2n), such as 2p²≤2n<3p² in the upper range.

Every prime power d dividing a successful site m satisfies d²≤2m. For odd d the stronger bound is d(d+1)≤2m. For d=pᵉ with p odd the triangular m=d(d+1)/2 actually attains v_p(m)=v_p(binom(2m,m))=e at this single prime. Other prime divisors can still obstruct full divisibility there. At 2 the valuation is precisely the binary digit sum. A successful site divisible by d=2ᵉ satisfies d(d−1)≤m. Since any d≤L visits the window, dyadic lengths satisfy L(L−1)≤n, and every nonempty length satisfies L²<4(n+L).

There is a second obstruction even when all prime powers are small enough. For every pair of distinct primes p<q the semiprime pq divides its own central binomial **if and only if** 3p≤2q and q≤2p. More generally if p≤q, 2k<p, and 2k(q−p)<p, then p never divides the central binomial of m=kpq. Euler's divergence of prime reciprocals implies arbitrarily large pairs meeting this proximity condition for each fixed k. In particular there are arbitrarily large squarefree semiprimes m at which every prime power d dividing m satisfies d²≤2m, but m does not divide its central binomial. These are actual Lean counterexamples to smoothness alone as a sufficient test, expressed by an unbounded-existence theorem.

**Outstanding lemma.** For every L, exhibit one endpoint n≥L for which both the lower-prime valuation conditions and the common upper-band quotient test hold. On the square-sieved progression from the previous entries, it is enough to obtain the recorded finite lower count while excluding only simple primes with no carries. A smooth window by itself leaves the newly identified forbidden bands.

The new files are `SmoothBands.lean`, `WindowBands.lean`, `SharpThreshold.lean`, `BinaryWindow.lean`, `PrimePairs.lean`, and `ClosePrimeFamilies.lean`.

All twelve research modules rebuilt sequentially on one CPU with the pinned toolchain and a hard limit of 4 GiB. All 35 audited declarations use exactly propext, Classical.choice and Quot.sound.

### Clearing all upper bands on one progression

For every length L, cutoff B, requested valuation surplus T, smoothness exponent u and positive modulus Q, there are fixed positive D,R with the following property at every X=D·t^R, t≥1. The endpoint is a multiple of Q. Every site m=X−s, 1≤s≤L, has the requested carry surplus at every prime up to B. At the same time every prime p>L dividing any site satisfies (p^v_p(m))^u≤m. For u=3, every p>L with p³>X−1 misses the entire window. Thus all the forbidden alternating upper bands of the preceding entry are simultaneously empty on this progression.

The arbitrary-length polynomial family with small full primary divisors comes from the existing upstream Balog–Wooley argument in OMA.PrimorialScreen, built on work credited in that file to @sobrien032, @RubberDuckDebug316, and @ZenithRains. The local small-prime requirements and modulus are imposed by dilating its parameter. To replay the original namespace with narrow Mathlib imports, first run python research/Erdos396/replay_primary_input.py BUILD_DIR. It extracts the namespace verbatim from the pinned upstream Git blob 0be28fbed7b20edb506ac3d40f210be367b33d80 into the build directory. Then compile PrimaryWindowInput, AllUpperBands, RootOrder and OrderWindows in that order after the preceding modules.

The order-sensitive refinement uses a fixed exponent r_s|R at each site. Throughout the same progression, X=s·y^r_s. For p>L visiting the site, the entire primary part P divides the evaluated cyclotomic factor of index i=ord_p(y), with i dividing both r_s and p−1 and P^r_s≤(y^r_s)^(2φ(i)). When i=1 the stronger P≤y−1 applies. A prime with P^r_s≥X must therefore share a nontrivial prime divisor of p−1 with the fixed r_s.

The 43 audited declarations, including the original polynomial-family input, use only propext, Classical.choice and Quot.sound. The new files compiled on one CPU with the pinned toolchain and a hard 4 GiB address-space limit.

**Outstanding lemma.** For each L, produce one member of such a family on which every visiting p>B with (p^v_p(m))^u≤m has v_p(m)≤v_p(binom(2m,m)) at its site. The order restriction on p−1 refines the upper part of this intermediate range. Neither small primary parts nor the absence of upper-band obstructions yet ensures the required carries here.

### A bound on how many offsets one prime can visit with a large primary part

The sites' labels can be selected pairwise coprime with a common exponent R coprime to Z! for any preassigned Z. The power-pattern induction retains these invariants by taking each new block coprime to R·Z!. At a site s with X≤P^(r_s) the resulting order divisor ℓ of p−1 exceeds Z and divides r_s. At distinct sites the possible sets of such ℓ are disjoint.

In particular, fix a prime p>L on this progression. For *any* set S of offsets at which there is some multiple t producing p|X−s and X≤P^(r_s), the theorem gives (Z+1)^|S|≤p−1. Each offset can have its own t. To prove this, take one divisor ℓ>Z at each of the offsets. These divisors are pairwise coprime and their product divides p−1. The carry surplus at small primes and the global primary-power bounds for p>L hold on the same family. The remaining obstruction is still obtaining all intermediate-prime carries for one common t at the required length.

The new declarations are in SeparatedOrders.lean and OrderCapacity.lean. The expanded audit checked 47 declarations. All use only propext, Classical.choice and Quot.sound under the same resource limits.

### Logarithmic lower cutoff and power-smooth counterexamples

For every L,u,T and modulus Q>0, there are constants C and B₀ such that every B≥B₀ admits an endpoint 2^B≤X≤2^(C·B), divisible by Q. Each site factors as X−s=s·z_s, 1≤s≤L. Every prime p|z_s satisfies B<p and (p^v_p(z_s))^u≤z_s. The z_s are pairwise coprime and each has at least u distinct prime factors. All small local carry surpluses through L still hold. To produce these windows, specialize the polynomial parameter to 2^B times the primorial of B; Chebyshev's elementary bound on the primorial gives the logarithmic lower cutoff. Removing s before applying the cyclotomic estimate yields the bound in terms of z_s itself.

A multiplier repairing a failing site must have a prime factor from this intermediate range. In particular, a multiplier d whose prime factors all satisfy p≤B or p^u>X works at any site if and only if the site already passes with d=1. This holds for every positive d≤B, and B grows at least as fast as log₂(X)/C.

The same two-sided restriction, considered on its own, is insufficient even at one site for any smoothness exponent u. Independently, for every u and all B≥2(u+1), there exists an m with 2^B≤m≤2^(C'·B) such that *every* p|m has B<p and (p^v_p(m))^u≤m, but m does not divide binom(2m,m). Here C'=(3+3(u+1)²)(u+1). The counterexample is a product of u+1 integers p+i·A with A the primorial of B and p chosen by Bertrand's postulate. The base-p polynomial has nonnegative coefficients whose sum is below p/2, so doubling gives no carry across any positive power of p. For any prime q, all but one full q-primary part of the individual factors divide a nonzero difference bounded by the interval width. This supplies the power-smooth bound without any primality assumption on the shifted factors. The previous semiprime examples only handled a square-root cutoff.

**Outstanding lemma.** Find a common endpoint whose actual intermediate primes all have sufficient carries. The explicit counterexamples prove that a per-site proof using just the logarithmic lower cutoff and arbitrarily strong power-smoothness cannot supply this lemma. The counterexample family in PowerSmoothFailure is distinct from the constructed multi-site windows.

The new files are LogarithmicBand, RoughMultiplier, PolynomialFailure, ShortProducts and PowerSmoothFailure. The additional ten declarations bring the axiom audit to 57. All use only propext, Classical.choice and Quot.sound with the pinned toolchain, one CPU, one Lean thread and the hard 4 GiB limit.

### A simple order-one obstruction inside the single-site power construction

At any prescribed offset s in a length-L window, the stronger per-site conditions can also fail to force the necessary carries. Fix L,u,T,Q and 1≤s≤L. For all sufficiently large B, a single positive exponent r depending on u and endpoints 2^B≤X≤2^(C·B) satisfy all the following properties simultaneously. The chosen site has the exact shape X=s·y^r, with r|y, Q|y and 2(u+1)φ(r)≤r. Every position in the window has the full requested small-prime carry surplus through B. Every prime dividing y^r−1 is greater than B, and its entire primary part has u-th power at most y^r−1. Nevertheless at the chosen site one prime p>B has valuation exactly one and no carry. Its order is one (y≡1 modulo p), with p^r<X. The other sites in this counterexample are only asserted to satisfy the small-prime conditions. Their simultaneous power shapes are an additional condition in the positive multi-site construction.

To see the obstruction, choose K divisible by the prescribed modulus and all necessary prime powers. Pick p by Bertrand above 2s(1+K)^r. CRT supplies y≡1 modulo p and y≡0 modulo K with y<pK. Write y=1+cp with 0<c<K. The natural polynomial for s((1+c·x)^r−1) has total coefficient mass less than p/2, so doubling its value at p creates no carry. At order one the full primary part divides y−1=cp, giving valuation exactly one. The primorial bound keeps B proportional to log X.

**Remaining obstruction.** A single site's simple order-one primes can defeat all its local hypotheses, even when all small-prime surpluses hold at every position. A positive existence argument must choose one parameter for the whole window and control these intermediate primes, for example through simultaneous time averages or a correlation between different sites. The full registered assertion remains open.

OrderOneFailure and InteriorExample add four kernel-checked declarations. The cumulative audit verifies 61 declarations with only propext, Classical.choice and Quot.sound.

### A positive power cutoff from the common parameter's digits

For every positive degree R, length L, and polynomial endpoint D·t^R, take H=128(L+1)(R+1). For each B=2^(2^J) and every interval of N=B^(2H+1) consecutive parameters on which the sites are positive, there is a single t for which every site X−s (1≤s≤L) has all the necessary carries at every odd prime L<p<B. This estimate is uniform in D and in the starting point of the parameter interval.

The finite test uses 2h+1 digits in base p. Among the upper h digits count c that force an outgoing carry, regardless of the preceding digit. Any genuine valuation failure must then have its lowest c+1 digits zero. On a complete period the test rejects exactly W(p)^h residues, with W(p)=⌊p/2⌋+p⌈p/2⌉ and W(p)≤4p²/5 for p≥3. The p-adic unit group is cyclic, so each translated residue of the site admits at most R parameter classes. In N consecutive parameters the number of candidate failures is consequently bounded by (⌊N/p^(2h+1)⌋+1)R·W(p)^h per site. This accounts for the same parameter at all positions.

The sum of reciprocals of primes in [2^a,2^(2a)) is at most 4 by the primorial estimate. On successive bands take the number of upper digits proportional to the reciprocal logarithmic scale, keeping each period below N. The geometric sum of all failure bounds is strictly smaller than N. This moves the lower carries from a logarithmic scale to an explicit positive power of the parameter range.

The files are DigitBlocks, DigitMass, ParameterFibers, ParameterCount, PrimeBands and PowerCutoff. The cumulative audit now covers 81 declarations. The new declarations depend on no axioms outside propext, Classical.choice and Quot.sound, with the pinned Lean/Mathlib, one CPU, one worker, and a hard 4 GiB address-space limit.

### Uniformly finite middle-prime tests

The common-parameter digit sieve and the Balog–Wooley power shapes now hold on the same arbitrarily distant windows. For each fixed L,u,T and Q>0 there is a constant C such that every site m=X−s has all the required valuations at every p with p^C≤X. At small primes through L it retains the surplus T, and Q|X. Writing m=s·z, every p|z lies above a logarithmic cutoff and satisfies (p^v_p(z))^u≤z. The proof dilates by the primorial before sieving the common parameter. The digit depth H is independent of this dilation.

The remaining tests form a uniformly bounded list even before examining the binomial coefficient. At each site there are fewer than C candidate prime factors counted with multiplicity. They are precisely the prime divisors p of m with X<p^C. Every candidate's entire primary part satisfies (p^v_p(m))^u≤m. The central-binomial valuation at such a prime is computed exactly by at most C levels, namely 1≤j≤C with p^j≤2(m mod p^j). The complete window succeeds if and only if the valuation test passes for every candidate. The candidate count follows by comparing the product with m using the smallest candidate prime.

**Outstanding lemma.** For each L, show that one of these windows passes the uniformly finite middle tests at every offset, or construct a successful block by another method. The bound C depends on L and the imposed smoothness exponent. The primes themselves still grow with the endpoint. Finitely many tests per site do not give the required simultaneous existence.

BoundedInterior and FiniteMiddle add six declarations. The 87-declaration cumulative audit uses only the standard axioms under the one-CPU, one-thread, hard 4 GiB limits.

### Positive density of windows with simple remaining primes

For every length L, prescribed surplus T, and positive modulus Q, there is a fixed multiple M of Q such that more than one quarter of all t in every sufficiently large interval [N,2N) have the following properties. Put X=Mt and C=1024(L+1)+3. At every site m=X−s, 1≤s≤L, all primes p with p^C≤X pass the exact binomial valuation test, and primes p≤L have at least T extra carries. Every prime p>L occurs in m to exponent at most one. The constant C depends only on L and the fraction 1/4 is independent of the modulus and surplus.

The proof reserves half of the parameter budget in the varying-depth digit sieve. It also proves that prime squares above the fixed threshold 16L+2 occupy at most one quarter of a dyadic interval of parameters once N is large enough. The progression modulus handles the smaller primes. Choosing a double-exponential cutoff on the scale of N gives the result for every sufficiently large N. See `dense_simple_power_windows` in DenseWindows.lean and `linear_interval_avoiding` in DenseLinear.lean. The linear progression and the earlier cyclotomic construction with uniformly small prime powers give separate families of windows.

On these positive-density windows the finite tests of FiniteMiddle reduce further. Once X≥L^C, each site has fewer than C candidate prime factors with X<p^C. Each candidate is simple, so precisely one actual carry at one of C levels suffices. The exact criterion is `simple_site_iff_one_carry`. The current audit prints 93 declarations; their only axioms are propext, Classical.choice and Quot.sound. The pinned checker ran on CPU 5 with one worker and a hard 4 GiB address-space limit.

**Remaining lemma.** For each L, exhibit common X such that at every site m and every remaining visiting prime p, at least one i≤C satisfies 2(m mod p^i)≥p^i. The established lower density concerns the simultaneous smaller-prime tests and squarefreeness. A simple prime p with p²>2m still supplies no carry, and the estimates here do not eliminate these or all the intervening primes.

### One common binomial divisibility

`weighted_iff_single_choose` in CommonBinomial.lean proves an exact reformulation of the leased statement. For each L it suffices, and is necessary, to find X>L divisible by ((2L+2)!)^(2L+2) with

`binom(X−1,L) ∣ binom(2X,X).`

For m=X−s, write z_s=m/s. The alignment makes the z_s pairwise coprime and all their prime factors exceed 2L. The recurrence for central binomial coefficients gives v_p(binom(2m,m))=v_p(binom(2X,X)) whenever p divides m and 2s<p. Consequently the site test is exactly z_s∣binom(2X,X). Their product is binom(X−1,L). This equivalence covers all prime-power multiplicities.

`dense_single_choose` in FilteredBinomial.lean combines this exact reformulation with the dyadic density theorem. For a fixed multiple M of any requested modulus, more than one quarter of t in every sufficiently large [N,2N) give a squarefree binom(Mt−1,L), and every prime divisor p with p^C≤Mt already divides binom(2Mt,Mt), where C=1024(L+1)+3. On these endpoints the single missing condition is inclusion of the remaining prime divisors of the first coefficient in those of the second. All 102 axiom prints passed in the pinned one-worker, 4 GiB setup. The public desk still listed this exact card as open with one active lease; no exact pending proof PR was found.

**Unresolved.** For each L find at least one such aligned X at which every remaining prime divides binom(2X,X), or directly establish the single displayed divisibility. The simultaneous endpoint condition is mathematically equivalent to the exact card. The positive-density theorem establishes the smaller-prime part.

### Carries from a cyclotomic root's first lift

The site m=s(v^h−1), with h positive and even, has an explicit test at a negative root v+1=p^e k. Put b=s h k and assume p does not divide b. The primary valuation v_p(m) is exactly e. Modulo p^(2e) the site is −p^e b. At each level i≤e where doubling b has no carry, doubling m has a carry at level e+i. In particular,

`v_p(binom(2m,m)) + v_p(binom(2b,b)) ≥ e.`

If 2b≤p, the whole site valuation passes automatically. More generally, a deficit forces p to divide binom(2b,b). For an actual root of order 2d at y in m=s(y^r−1), failure implies p^(1+v_p(y^d+1)) < 2s(r/d)(y^d+1). See NegativeRoots.lean and CarryTransfer.lean.

For a positive root v−1=p^e k the site's carry at level e+i agrees exactly with the carry at level i of b=s h k for i≤e. This applies to every order, even or odd. In particular if p is entirely absent from the site's binomial, i=ord_p(y) and p does not divide r, then the normalized Fermat quotient satisfies

`2 ((s(r/i)((y^i−1)/p)) mod p) < p.`

This restricts each remaining simple prime using just the first lift of the smallest positive root modulo p². The source is PositiveRoots.lean. All 120 axiom checks passed under the pinned one-worker, hard 4 GiB limit.

**Remaining lemma.** Prove the simultaneous single-binomial divisibility from the preceding entry for some aligned endpoint at each length. The lift tests now settle the indicated ranges unconditionally. They still permit simple primes whose normalized quotient is in the lower half and whose higher digits have no carry.

### Simultaneously repairing every old factor inside the smooth family

For any aligned endpoint X and prescribed power R dividing X, and arbitrarily large u, put X′=X u^R. The new u can be chosen so that each old m=X−s divides both the new site m′=X′−s and its new binomial binom(2m′,m′), with gcd(m,m′/m)=1 at every site. All old prime divisors are retained at exactly their previous multiplicity, including old failures.

For each visiting p>L let P=p^e be its full primary part. It visits only one offset s. The derivative XR is a unit modulo P. Adjust u=1+Pk so that X′−s is congruent to −P modulo P². All e required carries now occur in the next e levels. Chinese remaindering the finitely many square moduli keeps these classes simultaneously. The initial alignment takes care of the smaller primes. See PrimaryLift.lean and NestedEndpoints.lean.

This operation stays inside the original Balog–Wooley family D t^R. The checked theorem `nested_smooth_chain` constructs an infinite increasing sequence X_j on which any prescribed upper power-smoothness and bounded-prime surplus hold at all sites. At every step, binom(X_j−1,L) divides both binom(X_(j+1)−1,L) and binom(2X_(j+1),X_(j+1)). Each newly appended site quotient is coprime to its old site. The pinned one-worker, 4 GiB check reports 126 clean axiom prints.

**Remaining lemma.** Control the new prime divisors of the enlarged sites at the same step at which they first appear. The chain certifies the preceding coefficient against the next central binomial. The exact registered statement needs both coefficients at one endpoint.

### Arbitrarily many correct prime factors, uniformly few failures

The theorem `arbitrarily_many_passing_primes` holds for every length L, prescribed upper smoothness exponent w, small-prime cutoff B, surplus T, and positive modulus Q. It gives a fixed C such that for every K there are arbitrarily large multiples X of Q for which, at every one of the L sites, at least K distinct prime divisors pass with their full multiplicities and fewer than C distinct prime divisors fail. All primes with p^C≤X pass, the small primes retain the prescribed surplus, and each prime p>L visiting m=X−s still satisfies (p^v_p(m))^w≤m. Thus the proportion of successful prime divisors can be made arbitrarily close to one simultaneously at every site while retaining the upper smoothness condition.

An affine change of the common parameter preserves the digit sieve cost for primes coprime to the progression modulus. The repair classes for all old primary divisors make all primes dividing that modulus harmless. Their combination gives `repaired_power_window` with C=2+(2·digitDepth(L,R)+4)R, independently of the old endpoint and its prime divisors. Each dilation appends a positive factor coprime to the old site. Strict dilations therefore create arbitrarily many distinct factors, all of which can be made to pass at the next step. See AffineCutoff.lean, RepairedCutoff.lean and PassingPrimes.lean. ResearchAudit.lean lists all 137 distinct checked declarations. The pinned checker reported only standard axioms with one worker and a hard 4 GiB limit.

**Remaining lemma.** Eliminate the last, uniformly bounded number of new failures in one window, or prove an aligned X with binom(X−1,L) dividing binom(2X,X). A vanishing proportion of failures leaves the possibility of one new failed prime at every possible endpoint.

### Reproducing the complete research check

Run `python research/Erdos396/verify_carries.py /path/to/formal-conjectures /path/to/research-build --cpu 5` with the registered Lean v4.33.1 checkout and its Mathlib cache at revision 0df444a360eaa60ab8c11dca51a86af692955474. Choose a CPU available to the process. The script extracts the published power-family dependency from its pinned upstream Git blob, recompiles all 47 Lean modules in dependency order, and checks the named axiom reports in ResearchAudit.lean. It ran successfully against the shared cloud cache with one worker, one CPU and a hard address-space limit of 4294967296 bytes. All 137 reports matched the expected declarations and standard axiom list.

## 2026-11-30

### A degree-linear cutoff for primes with bounded local kernel

For a prime \(p\) away from \(R\), the size of the kernel of exponentiation by \(R\) on units modulo \(p^k\) is controlled uniformly in \(k\) by \(\gcd(R,p-1)\). More precisely, for odd \(p\) each fiber of \(t\mapsto Dt^R\) above a unit modulo \(p^k\) has at most \(\gcd(R,\varphi(p^k))\) elements. Ratios of two preimages are units whose orders divide both \(R\) and \(\varphi(p^k)\). If \(p\nmid R\), the factor \(p^{k-1}\) in the totient contributes nothing to this gcd.

`repaired_power_window_bounded_gcd` uses this bound in the digit sieve on the same progression that repairs all old factors. Fix a length \(L\), an aligned endpoint \(X>L\) divisible by \(R>0\), and a natural number \(G\). There are arbitrarily large \(u\) for which \(X'=Xu^R\) retains every old site factor at exactly its old multiplicity and settles its carry test. At every offset \(s\) from 1 to \(L\), every prime \(p\) satisfying both \(\gcd(R,p-1)\le G\) and \(p^{C_G}\le X'\) also passes at \(X'-s\), with its full multiplicity, where

\[
C_G=2+\bigl(256(L+1)(G+1)+4\bigr)R.
\]

Primes dividing \(R\) and exceeding \(2L\) cannot occur at any offset. The alignment covers the smaller primes. For \(G=1\), `repaired_power_window_coprime` gives \(C_1=2+(512(L+1)+4)R\) for primes with \(\gcd(R,p-1)=1\). The original all-prime bound is \(C_R\). The new bound is linear in \(R\) for fixed \(G\). The complete pinned replay rebuilt all 47 modules and passed 144 axiom checks, including the seven new declarations. It used one CPU, one Lean worker and a hard 4 GiB address-space limit.

**Remaining lemma.** For each \(L\), construct one aligned endpoint at which every newly introduced prime passes at its offset. In the windows above, potential new failures must either have \(\gcd(R,p-1)>G\) or exceed the cutoff \(p^{C_G}\le X'\). The single binomial condition \(\binom{X-1}{L}\mid\binom{2X}{X}\) remains open.

### A logarithmic digit budget for the repaired window

The exponential decay of the digit test gives a sharper valid depth
(H=4(1+lfloorlog_2(32(L+1)(G+1))floor)). Indeed
(((4/5)^4)^ile (1/2)^i), and (2^i>32(L+1)(G+1)) for the chosen
(i=H/4). The band sums and the repair progression use the same
parameter as before. The earlier linear-depth theorems remain available.

For an aligned (X>L) divisible by (R>0),
`repaired_logarithmic_window_bounded_gcd` gives arbitrarily large (u)
such that (X'=Xu^R) retains and repairs all old site factors with their
full multiplicities. At every site (X'-s) it also repairs every prime
(p) with (gcd(R,p-1)le G) and (p^{C_G}le X'), where
[
C_G=2+igl(8(1+lfloorlog_2(32(L+1)(G+1))floor)+4igr)R.
]
Choosing (G=R) applies to all primes on the **same** endpoint. Thus
the all-prime cutoff exponent improves from quadratic in (R) to
(O(Rlog((L+1)(R+1)))). The theorem on arbitrarily many passing
primes now uses this smaller (C_R) to bound the number of failed
prime factors per site on the smooth family.

The exact remaining claim is a common aligned (X) for which
every visiting prime outside this cutoff supplies the requisite
carries at its offset. The exact card and its equivalent condition
(inom{X-1}{L}midinom{2X}{X}) remain open.

The pinned replay checked 47 modules and 151 declarations with one CPU,
one Lean worker and a hard limit of 4294967296 bytes. The axiom audit
contains only propext, Classical.choice and Quot.sound.

### Repairing old factors with only simple new obstructions

Let \(L<X\) and assume \(X\) has the binomial alignment from
CommonBinomial. There are arbitrarily large \(u\) for which, at every
offset \(1\le s\le L\), the old site \(m=X-s\) divides the new site
\(n=Xu-s\) and its central binomial coefficient. The quotient \(n/m\)
is coprime to \(m\). At this same endpoint, every failing prime \(p\)
is simple at its site and satisfies \(Xu<p^C\), where
\(C=2\mathrm{logDigitDepth}(L,1)+2\) depends only on the length.

The CRT repair classes give one affine progression. Outside the slope
each prime square excludes at most one residue class per site. The
integer reciprocal-square sum and the incomplete-period count give
a square-sieve bound of at most half of the working interval. The
logarithmic carry sieve excludes fewer than half of that same interval.
Primes dividing the slope either miss the site or already pass by the
old-factor repair and alignment. Hence the two sieves can use a single
parameter.

The exact criterion `simple_factor_repair_criterion` reduces each repaired
site to checking that every prime divisor \(p\) of the new quotient
\(n/m\) with \(Xu<p^C\) supplies at least one base-\(p\) carry among the
first \(C\) levels. For each length what remains is finding an aligned
endpoint at which all these new-factor tests pass simultaneously.
The exact registered universal statement is still open.

The full pinned replay checked all 48 modules and 155 declarations on
one CPU with one Lean worker and the hard 4294967296-byte limit. The
four new axiom reports use only the three standard axioms.

### A shorter cutoff for the one-carry repair

The same linear extension can clear a larger range of visiting primes.
For a prime \(p\) dividing a site, the lowest digit is zero. If the
central binomial coefficient has zero valuation at \(p\), none of the
next \(h\) digits can reach the forcing threshold. The resulting
finite rejection set has exactly \(((p+1)/2)^h\) residues modulo
\(p^{h+1}\), where the division inside the count is integer division.
Its contribution per complete period is at most
\(p^{-1}(2/3)^h\) for odd primes. The generic prime-band argument and
the invertible affine residue count apply with this smaller period.

The square sieve now sums only over odd moduli above \(2L\). This
gives a leading term at most one quarter of the parameter interval
and leaves room for the incomplete-period error. It eliminates all
repeated obstructions outside the small-prime alignment, including
those between \(2L\) and the former square-sieve cutoff. The two
sieves therefore act on one parameter and the old factors are
retained and repaired as before.

The new cutoff is
\[
C=2\bigl(1+\lfloor\log_2(64(L+1))\rfloor\bigr)+2.
\]
The previous cutoff plus six is exactly \(4C\).
The exact middle-prime test still needs one carry for every prime
dividing a new quotient at a site and satisfying \(Xu<p^C\).
A common parameter succeeding at every one of these remaining tests
is still needed for the registered step.

The full pinned replay checked all 49 modules and 162 declarations
on one CPU with one Lean worker and a hard 4 GiB address-space limit.
The axiom audit contains only propext, Classical.choice and Quot.sound.
