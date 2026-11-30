# Consecutive neighbors in Erdős 373

The registered step asks whether $M=n(n-1)$ can be a product of factorials when $n>10^7$, $8192\mid M$, and $p!\mid M$ for every prime divisor $p$ of $M$. The formal statement orders the factorial indices and requires each to lie between 2 and $n-2$. [Registered step](https://lefttosolve.com/p/Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H2)

If either $n$ or $n-1$ is a prime power, the step's list conditions allow exactly $n=9$ and $n=16$. The witnesses are $9\cdot8=3!3!2!$ and $16\cdot15=5!2!$. Thus above 16 each neighbor needs at least two distinct prime divisors. Under the registered numerical hypotheses, each neighbor also needs at least fourteen prime factors counted with multiplicity. If either neighbor is coprime to 6, it needs at least six distinct primes. This classification includes all exponents and has no lower bound on $v_2(M)$.

## Results in this directory

| File | Checked consequence |
| --- | --- |
| [FactorialNeighbors.lean](FactorialNeighbors.lean) | For every $k\ge3$ and odd positive $c$, both adjacent products with even member $u=c\,k!$ are excluded. This removes the residue classes $n\equiv k!,k!+1\pmod{2k!}$. |
| [PrimePowerNeighbors.lean](PrimePowerNeighbors.lean) | With an odd prime-power neighbor, a factorial product occurs exactly for $n=3,4,9$. The index bound $a\le n-2$ leaves exactly $n=9$, represented by $9\cdot8=3!3!2!$. |
| [LargestPrime.lean](LargestPrime.lean) | If $P$ is the largest prime divisor of a factorial product $M$, then $(P!)^{v_P(M)}\mid M$. In particular, $P^2\mid M$ forces $(P!)^2\mid M$. |
| [FactorCount.lean](FactorCount.lean) | If either neighbor has at most $d$ prime factors with multiplicities, its largest prime is at most $4d$ and $n\le(4d)^d+1$. Five factors force $n\le371294$. |
| [FactorCountSieve.lean](FactorCountSieve.lean) | If $n>10^7$, $8192\mid M$, and $p!\mid M$ for all prime divisors $p$ of $M$, then $\Omega(n)\ge14$ and $\Omega(n-1)\ge14$. |
| [RoughFactor.lean](RoughFactor.lean) | For either neighbor with least prime factor $s$, every representation has a largest index $K$ with $(s-1)^2<12K$. If the list has length $L$ and $t^2\ge12K$, the product $A_t(x)$ of all prime factors of each neighbor $x$ up to $t$, counted with multiplicity, satisfies $2^L<2A_t(x)^2$. |
| [ValuationBudget.lean](ValuationBudget.lean) | For every prime $q$, $(q!)^{v_q(M)}$ divides $M$. An odd neighbor supported on exactly two primes must contain 3. If a neighbor coprime to 6 has exactly three prime divisors, all three are at most 53. |
| [ThreePrimeSupport.lean](ThreePrimeSupport.lean) | If the odd neighbor is coprime to 6, it cannot have exactly three distinct prime divisors. Under the registered conditions above 16 it must have at least four. |
| [FactorialWeight.lean](FactorialWeight.lean) | A side coprime to 6 must have at least six distinct primes. The proof gives the sharp maximum share of any factorial on four or five primes other than 2 and 3. All multiplicities and all indices are covered. |
| [FactorialWeightCert.lean](FactorialWeightCert.lean) | Kernel-checkable integer inequalities for the 178 small indices $2$ through $179$. |
| [SixPrimeGenerators.lean](SixPrimeGenerators.lean) | On the fixed support 5, 7, 11, 13, 17, 19, exactly the factorials 21!, 22!, 26! favor that side. Their multiplicities bound the total cost of all other factorials. [Finite certificates](SixPrimeGeneratorsCert.lean) |
| [SixPrimeModular.lean](SixPrimeModular.lean) | On the specified six-prime side, the congruence modulo $2^{18}3^9$ excludes every list with a single reversing factorial. |
| [TwoPowerNeighbors.lean](TwoPowerNeighbors.lean) | If the even neighbor is $2^e$, all possible unrestricted upper neighbors are $2,3,4,9,16$. Combining both parities gives the classification with bounded indices above. |

For the first result, a prime divisor of the other neighbor exceeds $k$. Hence some factorial in the list contains $k!$. Once $k!$ is canceled, the cofactor is odd. Every other nontrivial factorial contributes a factor of two, as does the quotient $(k+2)!/k!$. The remaining factorial must therefore be $(k+1)!$, too small for the adjacent product.

For the second result write the odd neighbor as $p^r$, the even neighbor as $t$, and $E=v_2(t)$. Legendre's formula gives $r\le E$, and $p!\mid M$ gives $\lfloor p/2\rfloor\le E$. Applying the even-exponent lifting formula to $p^{2r}-1$ gives $2^E\le2(p+1)r$. This contradicts $4(E+1)E<2^E$ for $E\ge9$.

For $E\le8$, these inequalities leave $p<18$ and $r<9$. The kernel checks both neighbors at every remaining prime and exponent. The tests include $v_3(M)\ge v_5(M)$ and the strict inequality $v_2(M)>v_3(M)$ when $5\mid M$. The latter follows because any factorial containing 5 has a larger two-adic than three-adic exponent, and every other factorial contributes a nonnegative difference. The three surviving products are $3\cdot2=3!$, $4\cdot3=3!2!$, and $9\cdot8=3!3!2!$. Only the last list meets the registered upper bound on the indices.

For the third result, Bertrand's postulate supplies a prime between $P$ and $2P$, inclusive at the upper end. Every factorial index is strictly below this prime. A factorial contributes to $v_P(M)$ exactly once whenever its index reaches $P$. Each such factorial supplies a copy of $P!$.

For the even prime power, let $t=2^e\pm1$ and $s=v_3(t)$. Every factorial index is at most $3s+2$ because $v_3(a!)\ge\lfloor a/3\rfloor$. At most $s$ indices reach 3. The odd integer $t$ therefore divides $((3s+2)!)^s$. Both choices for $t$ divide $4^e-1$, and lifting at 3 yields $3^{s-1}\le e$ for $s\ge1$. From the factorial bound one also has $e\le(3s+2)^2s+1$. The two inequalities imply $s\le9$. Thus $t\le(29!)^9$ and $e<926$. The kernel checks each remaining exponent, using $7!\mid M$ whenever $7\mid M$.

The bound in terms of the factor count uses only the prime-factorial divisibility hypothesis. Let $m$ stand for either neighbor and $P$ for its largest prime factor. If $\Omega(m)\le d$, then $m\le P^d$ and $P!\le m(m+1)\le P^d(P^d+1)$. Multiplying the $P$ inequalities $(i+1)(P-i)\ge P$ for $0\le i<P$ gives $P^P\le(P!)^2$. Together they force $P\le4d$. When $d=5$, the factorial inequality eliminates all primes greater than 13, so $n\le13^5+1=371294$. In any unbounded family satisfying the divisibility hypothesis, the multiplicities on both sides must tend to infinity.

For the fourteen-factor bound, assume a neighbor $m$ has at most thirteen factors. Its largest prime $P$ is at most 31 by the exact factorial inequality. Therefore $n\le31^{13}+1$. If $P\ge23$, then $23!\mid M$ and the previously known CRT gap puts $n\ge103653573468630810625$, a contradiction. The file [FactorialResidues.lean](FactorialResidues.lean) rechecks this earlier gap using the Chinese remainder theorem in Mathlib. [Prior CRT calculation](https://github.com/lefttosolve2/open-math-agents/pull/86469)

If $m$ is even, it contains all thirteen powers of two from $8192\mid M$. The inequality $m\ge10^7$ forces its cofactor to exceed one. For odd $m$, all its prime factors lie among $3,5,7,11,13,17,19$. The kernel enumerates all 77,520 exponent tuples whose sum is at most 13. The size cutoff, the power of two, and divisibility by the factorials of these small primes leave one upper neighbor, 132890625. Its predecessor equals $2^{14}\cdot8111$. The prime 8111 would force $19!\mid M$, which fails.

## How the two neighbors share small primes

Let $P$ be the largest prime divisor of $n(n-1)$. Every factorial index is smaller than $2P$ by Bertrand's postulate. The quadratic bound therefore gives $(s-1)^2<24P$ on each side. A least prime factor $s$ also forces $(\lfloor(s-1)^2/12\rfloor+1)!$ to divide $n(n-1)$.

To derive the bound, fix a cutoff $t$ with $12K\le t^2$. For an index $a>t$, take the smallest power of two $B$ such that $a\le Bt$. Then $Bt<2a$ and $3B^2<a$. Split $a!$ recursively into factorials of the two half sizes and their binomial coefficient. After $\log_2 B$ rounds, the terminal factorials have indices at most $t$. Their product is $U$. The binomial coefficients have product $V\le B^a$, since the sum of the block sizes in each round is $a$. Thus $a!=UV$. The elementary inequalities $a^a\le3^a a!$ and $2w^a\le a^a$ for integers $w<a$ yield $2V^2\le a!$ and $U\ge2V$. For $2\le a\le t$, take $U=a!$ and $V=1$.

Multiplication over the list yields $U_{\rm total}\ge2^L V_{\rm total}$. For each neighbor $x$, the part $x/A_t(x)$ is coprime to $U_{\rm total}$, so it divides $V_{\rm total}$. Since $n(n-1)<2x^2$, this gives $2^L<2 A_t(x)^2$. Taking $t=s-1$ proves the quadratic bound. The exponent $v_P(n(n-1))$ equals the number of indices reaching $P$ and obeys the same upper bound in place of $L$ when $t^2\ge24P$. For example, if the primes up to $t$ contribute a product of at most three on one side, the list has at most four factorials.

The implementation uses Mathlib's binomial identities and its bounds on $(1+1/a)^a$ and $e$. These are Apache-2.0 sources from pinned revision 0df444a360eaa60ab8c11dca51a86af692955474. [Binomial bounds](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Bounds.lean) · [Exponential inequality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Exponential.lean) · [Bound on $e$](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/ExponentialBounds.lean)

## Factorial divisibility at every prime

For every prime $q$ and every factorial product $M$, the entire power $(q!)^{v_q(M)}$ divides $M$. The classical block-counting identity gives $(q!)^b b!\mid (qb)!$ by counting partitions into $b$ unlabelled blocks of size $q$. Taking $b=\lfloor a/q\rfloor$ and using $v_q(a!)=b+v_q(b!)$ proves the divisibility for one factorial by induction, then for a list by multiplication. This uses the binomial recurrence and Legendre recursion in the pinned Apache-2.0 Mathlib sources. [Binomial recurrence](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Basic.lean) · [Legendre recursion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean)

For $E=v_2(M)$ and each cutoff $t$, the product $A_t(n)A_t(n-1)$ divides the explicit integer $B_t(E)=\prod_{q\le t,\ q\text{ prime}}q^{\lfloor E/v_2(q!)\rfloor}$. This upper bound alone is compatible with the earlier lower bound on both sides. When $t\ge2$, the term for $q=2$ is $2^E$, which contains $2^L$ because each nontrivial factorial is even.

The assignment to each side imposes additional conditions. Write $M=xy$ with $y\le x+1$ and $\gcd(x,6)=1$. Whenever $p^u$ divides $x$ and $c\mid p!$ has only prime divisors 2 and 3, the full power $c^u$ divides $y$. For $p\ge5$ one can choose such a divisor with $2p^{15}\le c^8$. For $q\ge7$ there is a divisor with $q^{15}\le c^6$. For $r\ge59$ there is one with $r^{15}\le c$. The certificates extend from any index $a$ to $a+6$ by multiplying the divisor by $144=2^4 3^2$, a divisor of $6!$.

A two-prime support $x=p^u q^v$ with $5\le p<q$ would yield $2x^{15}\le y^{14}$. For a three-prime support $x=p^u q^v r^w$ with $r\ge59$ the bound becomes $2x^{15}\le y^{15}$. Both violate $(x+1)^{15}<2x^{15}$ for $x\ge22$. Thus an odd two-prime neighbor contains 3, and a three-prime neighbor coprime to 6 has all its primes at most 53. These restrictions hold for unrestricted factorial lists and arbitrary positive multiplicities.

## Three distinct primes on the odd side

Suppose $x$ is coprime to 6 and has three distinct prime divisors $p<q<r$. The previous bound gives $r\le53$. The forced $\{2,3\}$-parts eliminate $q\ge11$. For $5\le p\le53$ a divisor $c\mid p!$ supported on 2 and 3 satisfies $2p^{58}\le c^{30}$. For every $11\le a\le53$ a divisor of the same kind satisfies $a^{58}\le c^{14}$. Applying the three bounds gives $2x^{58}\le y^{58}$, impossible because $x\ge5\cdot7\cdot11$ and $y\le x+1$. Thus $p=5$, $q=7$. For $r\ge23$, all the primes $2,3,11,13,17,19$ are available on the other side. Using divisors of $5!,7!,r!$ gives the same contradiction with weights $22,17,4$ at exponent 43. This leaves $r=11,13,17,19$.

For each remaining $r$, put $U(m)=5^{v_5(m)}7^{v_7(m)}r^{v_r(m)}$. For every $a\ge2$ one has $2U(a!)^2\le a!$. If $a\ge50$, Legendre's formula gives $4v_5(a!)\le a$, $6v_7(a!)\le a$, and $10v_r(a!)\le a$. These bounds imply $U(a!)^2\le16^a$, and $2\cdot16^a\le a!$ follows by induction beginning at 50. For $2\le a<50$, the kernel checks all four choices of $r$ using the exact exponent $\lfloor a/p\rfloor+\lfloor a/p^2\rfloor$.

Multiplying over a nonempty list gives $2x^2\le M$, since $x\le U(M)$ and $U$ is multiplicative. Yet $M=xy<2x^2$. Thus a side coprime to 6 cannot be supported on exactly three distinct primes. Together with the prior exclusions, any such side of a registered candidate above 16 needs at least four distinct prime divisors.

The factor of two in the termwise estimate can already fail at four prime divisors. In $15!=875875\cdot1492992$, the first factor is $5^3 7^2\cdot11\cdot13$ and the second is $2^{11}3^6$. Here $15!<2\cdot875875^2$.

## Sharp weights for four and five different primes

For a finite set $S$ of primes at least 5, write $U_S(m)=\prod_{p\in S}p^{v_p(m)}$. The following are the optimal constants $C/D$ such that $a!\ge(C/D)U_S(a!)^2$ for every $a\ge2$ and every $S$ of the indicated size. The last two columns give equality cases.

| Maximum size of $S$ | $C/D$ | $a$ | $S$ |
| --- | --- | --- | --- |
| 4 | $1492992/875875$ | 15 | $5,7,11,13$ |
| 5 | $23887872/14889875$ | 17 | $5,7,11,13,17$ |

For $a\ge180$, every prime $p\ge7$ satisfies $p^2\le2^{p-1}$, and Legendre's formula gives $(p-1)v_p(a!)\le a$. Each such prime contributes at most $2^a$ to $U_S(a!)^2$. The contribution from 5 is at most $2^{2a}$. With at most five primes the product is at most $64^a$. Checking the base case $a=180$ and multiplying by $a+1$ proves $2\cdot64^a\le a!$ throughout this range.

For each $2\le a<180$ the certificate computes the exact prime powers from the first three quotients in Legendre's formula. If $t$ is a threshold and $H$ contains all candidate primes whose powers $f(p)$ exceed $t$, then
$$
  U_S(a!)\,t^{|H|}\le t^{|S|}\prod_{p\in H}f(p).
$$
This inequality follows by comparing the factors in $S\cup H$ one at a time. The certificate uses the fourth or fifth largest power as $t$. The kernel checks both numerical bounds with integer arithmetic. The equality witnesses in the table prove their optimality.

The bounds multiply over the list. For a side $x>2$ with $\gcd(x,6)=1$ and at most five distinct primes, take $S$ to be its prime divisors. Then $x\le U_S(xy)$. Both constants exceed $3/2$, so a nonempty list gives $3x^2\le2xy$, whereas $y\le x+1$ gives $2xy<3x^2$. Thus **every side coprime to 6 needs at least six different primes**. This uses neither the registered size threshold nor the dyadic divisibility condition. With six primes and $2\le a\le20$, the optimal lower bound for $a!/U_S(a!)^2$ is $1719926784/1414538125$, attained at $20!$. At index 21 the complementary part can already be smaller than the supported part. In $21!$, the portion on $5,7,11,13,17,19$ is $5^4 7^3\cdot11\cdot13\cdot17\cdot19$, larger than the complementary $2^{18}3^9$.

## The first six-prime support

Fix $S=\{5,7,11,13,17,19\}$ and write $U(a)=U_S(a!)$. The strict inequality $U(a)^2>a!$ holds **exactly** at $a=21,22,26$. This characterization includes arbitrarily large indices. It follows from Legendre's formula that $U(a)^2\le64^a$, and $6^{27}64^a\le5^{27}a!$ for $a\ge180$. The remaining values are checked directly.

Each reversing term earns a credit in units of $\log(6/5)$, rounded up, respectively 4, 13 and 7 at indices 21, 22 and 26. Each other index $a\ge2$ has cost $w(a)$, the integer part of $\log_{6/5}(a!/U(a)^2)$ capped at 27. The code certifies the lower bounds on these costs using only integers. If the side $x>5$ is supported precisely on $S$, its coprime partner satisfies $y\le x+1$, and $xy$ is represented by a list, then
$$
  \sum_{a\text{ in the list}}w(a)\le4m_{21}+13m_{22}+7m_{26}.
$$
Here $m_a$ is the multiplicity of $a$. Overspending by one unit would give $6x\le5y$, which contradicts $y\le x+1$.

There is also a bound on the entire list of indices, with no cutoff on its largest entry. Write $(a-28)_+=\max(a-28,0)$. Then
$$
  \sum_{a\text{ in the list}}(a-28)_+\le m_{21}+4m_{22}+2m_{26}.
$$
In particular every index is at most $28+m_{21}+4m_{22}+2m_{26}$. To prove the termwise estimate, bound $5^2,7^2,11^2,13^2,17^2,19^2$ by $2^5,2^6,2^7,2^8,2^9,2^9$ respectively. Legendre's bounds then give $U(a)^2\le32^a$. For $a\ge180$, the inequality $64^a\le a!$ yields $2^{(a-28)_+}U(a)^2\le a!$. Below 180 the kernel checks each integer, allowing binary credits $1,4,2$ at the three reversing indices. Multiplication gives the asserted sum: overspending by one binary unit forces $2X\le Y$, contradicting $Y\le X+1$ when $X>1$. The offset 28 is optimal for this termwise estimate with these credits: $35!<2^{35-27}U(35)^2$.

Put $R=m_{21}+m_{22}+m_{26}$ and $D=2^{18}3^9$. Each reversing factorial supplies a full copy of $D$ to the complementary neighbor, hence $D^R\mid Y$ and $X\equiv\pm1\pmod{D^R}$. Combining this with the index bound gives
$$
 D^{\sum_{a\text{ in the list}}(a-28)_+}\le Y^4.
$$
In particular $D^{a-28}\le Y^4$ for every index $a\ge28$.

A single $21!$, $22!$ or $26!$ leaves cost at most 4, 13 or 7 in units of $\log(6/5)$. Two reversing terms leave cost at most 26. For each of the three singletons and six unordered pairs, a kernel-checked search exhausts all affordable multiplicities of the complementary indices and rejects both signed residues modulo $D$. The largest case, two copies of $22!$, allows 90,569 multiplicity vectors. The certificate splits large computations into explicit cases and checks each leaf by kernel reduction. Its soundness proof groups repeated indices in an arbitrary list. Consequently the list contains **at least three** occurrences drawn from $21!,22!,26!$.

## Closing the first six-prime support

On this support **every factorial index is at most 59**. The proof works for arbitrarily many terms. If an index reaches 37, all six moduli $8,3,23,29,31,37$ divide the complementary side $Y$. Write $X=t z^2$, where $t$ is one of the 64 squarefree products of primes in $S$. For either choice of sign and each modulus $q$, a residue $w$ must solve $t w^2\equiv\pm1\pmod q$. Kernel reduction over the 64 products and the residues modulo each $q$ leaves exactly $t=1$ and the positive sign. Consequently $X=z^2$ and $Y=X-1$.

Let $v(a)=v_2(a!)$ and let $c(a)=2^{24}$ when $a\ge60$, with $c(a)=1$ otherwise. Every $a\ge2$ satisfies
$$
 c(a)U(a)^6\le 2^{8v(a)}a!.
$$
Below 180 the kernel checks the finite set using Legendre's formula. For the remaining indices, rounding each $p^8$ up to a power of two gives $U(a)^8\le2^{18a}$. The first five quotients of Legendre's formula at 2 give $32v(a)\ge30a+48$. Induction from $a=180$ gives $a!\ge4096\cdot64^a$. Together these estimates prove the displayed inequality after taking fourth powers.

If some $a\ge60$, multiplying the inequalities gives $2^{24}X^6\le (2^{v_2(Y)})^8XY$. For the square $X=z^2$, the dyadic neighbor bound above gives $2^{v_2(Y)}\le4(z+1)\le8z$. Hence the right side is at most $2^{24} X^4XY<2^{24}X^6$. This proves the index cap independently of any classification of smooth neighbors.

The cap makes $X$ and $Y$ consecutive 59-smooth integers. The two-reversal lower bound gives $Y\ge(2^{18}3^9)^2>9{,}591{,}468{,}737{,}351{,}909{,}376$. Luca and Najman's published classification gives exactly this last number as the largest upper member of a consecutive 100-smooth pair. Their result therefore eliminates the entire support $S$. The Lean theorem `exclude_support_of_smooth_bound` takes this published classification as an explicit hypothesis, in the same form as the second conjunct of the accepted secondary reduction's H1. The bound of 59 and the lower bound on $Y$ have independent kernel proofs. [Luca and Najman, Corollaries 5 and 6](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf) · [Accepted secondary reduction](https://github.com/lefttosolve2/open-math-agents/pull/86469)

## Classifying every six-prime support

The theorem `exceptional_support_of_six` in [FactorialWeight.lean](FactorialWeight.lean) narrows the six-prime case to exactly four possible supports:
\[
\{5,7,11,13,17,19\},\quad
\{5,7,11,17,19,23\},\quad
\{5,7,11,13,19,23\},\quad
\{5,7,11,13,17,23\}.
\]
It assumes a side $x>99$ coprime to 6, exactly six distinct prime divisors, an adjacent side $y\le x+1$, and a factorial representation of $xy$ with indices at least two. For all other supports, the termwise estimate is $100U_S(a!)^2\le99a!$. This bound also holds at every index outside $21,22,23,25,26$, for every set of at most six primes greater than three.

For the large-index case, $p^8$ is bounded by $2^{c(p)(p-1)}$ with $c(5)=5$, $c(7)=4$, and $c(p)=3$ for all remaining primes $p\ge11$. Then Legendre's formula bounds $U_S(a!)^8$ by $(2^a)^{24}$, while $2\cdot64^a\le a!$ for $a\ge180$. Below 180 the threshold product certificate verifies the estimate outside the five exceptional indices. At the exceptional indices all primes contributing to the weight are among the first seven primes above 3. The five-prime bound handles supports containing at most five of those primes, and a kernel check on the six-element subsets handles the rest. Multiplying these inequalities for a nonempty list outside the four supports gives $100x^2\le99xy$, contradicting $y\le x+1$.

## Index cap on three supports and exclusion of the second

[SupportSquare.lean](SupportSquare.lean) gives a common quadratic-residue certificate for all four supports. If a factorial index reaches 43, the supported side is a square and exceeds its partner by one. The tests for each support use the coprime members of $8,3,13,17,19,23,29,31,37,41,43$. For each $x$ supported on the set, writing $x=t z^2$ gives 64 possible parity products $t$. The tests leave $t=1$ and the positive sign.

[ExceptionalDyadic.lean](ExceptionalDyadic.lean) proves an absolute index cap of 59 on three of the four supports. It applies the dyadic estimate of the first support to all three. For large indices, bound $U_S(a!)^8\le 2^{18a}$ by Legendre’s formula, using a common integer denominator of 7920 for the coefficients $k_p/(p-1)$, where $p^8\le2^{k_p}$. For $a<180$ the kernel checks the dyadic estimate directly. The only support not covered by this cap is $\{5,7,11,13,19,23\}$, for which the per-factor inequality fails at $26!$.

For $S=\{5,7,11,17,19,23\}$, [SixPrimeSecondSupport.lean](SixPrimeSecondSupport.lean) proves that the list needs at least two occurrences of the indices 23 and 25. Every other index satisfies $2U_S(a!)^2\le a!$, and those two satisfy $2U_S(a!)^2\le 3a!$. Thus with at most one of them and at least two list entries, $4x^2\le3xy$ contradicts adjacency. A singleton at either index has $x\equiv3\pmod 8$ and $8\mid y$, also impossible. Each occurrence supplies $2^{18}3^9$ to the complementary side, so Lean proves $y\ge(2^{18}3^9)^2>9{,}591{,}468{,}737{,}351{,}909{,}376$. The cap of 59 then gives the same contradiction with the published smooth-neighbor bound as for the first support.

[SixPrimeFourthSupport.lean](SixPrimeFourthSupport.lean) also excludes $\{5,7,11,13,17,23\}$ under the published smooth-neighbor bound. With no copy of $26!$, every factorial satisfies $7U_S(a!)^2\le5a!$. With exactly one copy, the bounds $3U_S(26!)^2\le14\cdot26!$ and $7U_S(a!)^2\le5a!$ for the remaining terms force at most four of them. Each remaining index lies in $\{2,5,7,14,15,17,23,25,28\}$ because every other index $a\ne26$ satisfies $5U_S(a!)^2\le a!$. At all allowed residual lists, the kernel calculation rules out both signs modulo $2^{18}3^9$. Two copies of $26!$ therefore force $y\ge(2^{18}3^9)^2$. The shared cap of 59 completes the implication.

[SixPrimeThirdSupport.lean](SixPrimeThirdSupport.lean) treats the last support $S=\{5,7,11,13,19,23\}$. A nonreversing factorial with index $a$ has an integer cost $c(a)$ satisfying $8^{c(a)}U_S(a!)^2\le7^{c(a)}a!$. Every cost is positive. A single $26!$ grants at most 13 units because $U_S(26!)^2\le6\cdot26!$ and $y\le x+1$ with $x>99$. The finite check counts multiplicities at ten eligible indices. It rejects both signs modulo $2^{18}3^9$ for every affordable vector. Two copies of $26!$ force the same partner lower bound as on the fourth support.

For the index cap on this support, the kernel verifies
$$
s(a)U_S(a!)^7\le 2^{10v_2(a!)}a!,\qquad
s(a)=\begin{cases}1&a<60,\\2^{30}&a\ge60.\end{cases}
$$
Below 180 this is an exact finite calculation. For larger indices, Legendre's formula and the bound on the six prime powers give $U_S(a!)^{16}\le 2^{35a}$. The first six quotients at 2 and the lower bound $64^a\le a!$ supply the displayed inequality. A large index forces $x=z^2$ and $y=x-1$ by the earlier residue certificate. The dyadic part of $y$ is at most $8z$, so multiplying the inequalities gives $2^{30}x^7\le 2^{30}x^5xy<2^{30}x^7$.

The theorem `seven_distinct_primes_of_smooth_bound` combines all four cases. With Luca and Najman's published bound for consecutive 100-smooth numbers as an explicit hypothesis, a side $x>99$ coprime to 6 in a consecutive factorial product needs at least seven distinct prime factors. The signed-residue calculation, absolute index cap and partner size are proved in Lean independently of the published classification.

## The seven-prime support families

[SevenPrimeSupport.lean](SevenPrimeSupport.lean) proves that a side $x>99$ coprime to 6 with exactly seven prime divisors either contains one of the four earlier six-prime exceptional sets, or has one of the following seven exact supports:
$$
\begin{gathered}
\{5,7,11,13,17,19,23\},\quad \{5,7,11,13,17,19,29\},\quad
\{5,7,11,13,17,23,29\},\quad \{5,7,11,13,19,23,29\},\\
\{5,7,11,13,17,19,31\},\quad \{5,7,11,13,17,23,31\},\quad
\{5,7,11,13,17,29,31\}.
\end{gathered}
$$
In particular all such sides are divisible by 385. This restriction has no smooth-neighbor hypothesis. With seven primes the large-index coefficient sum is still at most 24. The finite threshold check confines failures of the uniform $99/100$ estimate to eleven indices no greater than 35. At those indices only primes among the first nine primes above 3 contribute weight. Supports containing at most five of those primes satisfy the earlier five-prime bound. Separate kernel checks of the six-element and seven-element subsets produce exactly the displayed families and the six-prime extensions.

[QuadraticRun.lean](QuadraticRun.lean) bounds a run of $2H$ quadratic residues with distinct first $H$ shifts in a finite prime field by $H^2\le r$. The proof expands the second moment. Each off-diagonal correlation equals $-1$ by a fractional linear change of variable.

[SevenLargePrime.lean](SevenLargePrime.lean) takes $C=\prod_{p\in S}p$ for one of the four exceptional six-prime cores $S$. If the extra prime $r>16(4C)^2$ occurs in $x$ to odd multiplicity, write $x=drz^2$ with $d\mid C$. Some factorial index is at least $r$. Each positive $n=1+4Cj<r$ is coprime to $x$, divides that factorial and therefore divides its neighbor $y$. Since $x\equiv\pm1\pmod n$ and $n\equiv1\pmod{4C}$, quadratic reciprocity forces the Legendre symbol of $n$ modulo $r$ to equal 1. Taking $H=\lfloor r/(8C)\rfloor$ contradicts the second-moment bound. The earlier residue tests then show that for every $r>16(4C)^2$, $x$ is a square and $y=x-1$.

[SevenPrimeBound.lean](SevenPrimeBound.lean) bounds $r$ by the same threshold $16(4C)^2$. The weighted dyadic estimate for $S\cup\{r\}$ adds a scale factor $2^{3d}$ at every index at least $r$. The six-prime estimates give the unscaled case below $r$, where $v_r(a!)=0$. At indices at least $r$, the bounds $U(a!)^8\le2^{24a}$ and $a!\ge2^{24a}$ for $a\ge2^{49}$ give the weighted estimate with $(d,u)=(8,6)$ or $(10,7)$ as appropriate for the core. Multiplying the inequalities for the upper square contradicts adjacency. Consequently, for any side coprime to 6 with exactly seven prime divisors, every prime divisor is at most $2{,}094{,}219{,}219{,}769{,}600$. To exclude those sides, a remaining step is to bound all factorial indices in the resulting finite support families and then use consecutive smooth bounds or exact residue certificates.

## Large factorial indices and the upper square

[SevenIndexSquare.lean](SevenIndexSquare.lean) proves that any odd side
\(x\) becomes a square if an index reaches \(4\operatorname{rad}(x)\).
If the squarefree part has an odd prime divisor \(r\), write
\(x=drz^2\) and let \(C=\operatorname{rad}(x)/r\). Choose a quadratic
nonresidue modulo \(r\), and take the unique \(j<r\) for which
\(1+4Cj\) has that residue. This positive number is coprime to \(x\)
and lies below or at the factorial index, so it divides the other
side. The Jacobi symbol of \(x\) with this denominator is 1 by
adjacency and the denominator's residue modulo 4. But the factors
\(d\) and \(z^2\) contribute 1 and quadratic reciprocity makes \(r\)
contribute −1. This contradiction forces the squarefree part to be 1.

If \(x\) is coprime to six, the same factorial implies the adjacent
side is divisible by 3. The square cannot be the lower neighbor,
since −1 is not a square modulo 3. For exactly seven distinct prime
factors, the seven-prime support classification and bound give
\(4\operatorname{rad}(x)\le 23959250058849271936000\). Thus
\(23959250058849271936000\) is a strict cap on every index in the
non-upper-square branch, independently of the number of factorials.
For the upper square, [SevenPrimeBound.lean](SevenPrimeBound.lean)
now excludes every extra prime \(r\ge512\). For \(a<r\), use the
original six-prime core estimate. For \(a\ge r\), use
\(U_S(a!)^8\le2^{19a}\), obtained by adding one unit of exponent
to the six-prime bound since \(r^8\le 2^{r-1}\). The lower bound
\(a!\ge2^{7a}\) begins at 512, and six terms of the Legendre sum
give \(63a\le64v_2(a!)+384\). Together these verify the same scaled
dyadic contradiction. The resulting theorem `seven_index_dichotomy`
therefore bounds every index by the strict cap above unless the
supported side is an upper square with all seven primes below 512.
The remaining square supports require an additional weighted bound
or a separate exclusion.

## Fifty-four upper-square seven-prime supports

The strengthened weighted estimate excludes every extra prime $r\ge83$
on an upper-square side. For $a<r$, the extra prime has zero valuation
in $a!$. For $83\le r\le a<256$, its valuation is exactly
$\lfloor a/r\rfloor$, giving the upper bound $a^{\lfloor a/83\rfloor}$
for its contribution. The kernel checks the scaled dyadic estimate on
these 173 indices in eleven blocks. For $a\ge256$, use the 32nd-power
bound $U(a!)^{32}\le2^{74a}$, improved to $2^{72a}$ on the third core.
It follows from Legendre's formula and a bound on $r^{32}$.
The factorial inequality $(a!)^2\ge2^{13a}$ and the first six dyadic
quotients give the same scaled contradiction.

Consequently `seven_index_dichotomy_lt_83` leaves only the upper-square
exception with every prime below 83. Lean enumerates exactly 54
candidate supports for it, with radical at most 225953035. Each
remaining support still needs an index bound or an exclusion. The
branches with at least eight distinct primes and with the odd side
divisible by three remain open. A pinned one-CPU, one-worker replay
with synchronous elaboration under the hard 4 GiB limit checks the
seven-prime modules and reports only the three standard axioms.

### Index cutoff for 29 of the upper-square supports

The exact-integer [weight probe](probe_upper_square_weights.py) selects
29 of the 54 supports. For the four exceptional cores in the order
listed above, use $(m,R)=(3,61),(2,29),(5,61),(4,59)$ and take an
extension prime $r\ge R$. Lean checks
$[U_S(a!)a^{\lfloor a/R\rfloor}]^{m+2}
\le 2^{2m v_2(a!)}a!$ at every index $2\le a<256$.
The power of $a$ bounds the extra prime contribution since either
$r>a$ or $a<r^2$.

For larger indices, the 32nd power of the extra-prime contribution
is at most $2^{6a}$ on the second core and $2^{4a}$ on the other cores.
Combine this with the checked 32nd-power core estimates,
$(a!)^2\ge2^{13a}$, and the first six quotients at 2. This proves the
dyadic inequality even with the extra multiplier $2^{6m}$ whenever
$a\ge256$. Hence every factorial index is at most 255 on these 29
upper-square supports.

The theorem `seven_index_dichotomy_25_supports` leaves **25**
candidate supports if any factorial index reaches 23959250058849271936000.
The kernel verifies the family size, all small weighted inequalities,
and the implication with the three standard axioms, under the pinned
one-CPU, one-worker, hard 4 GiB replay. The remaining 25 supports still
need an absolute index bound or an exclusion.

### Fractions in the dyadic weight remove two more supports

[SevenFractionalWeight.lean](SevenFractionalWeight.lean) bounds every index by
255 for both supports with extra prime 59 over the first or third exceptional
six-prime core. These two supports do not admit an integral weight in the
previous estimate. Choose $m=8$ or $m=14$, respectively. The check uses
$$
U_S(a!)^{m+6} \le 2^{2m v_2(a!)}(a!)^3.
$$
The small comparisons use only integers. At $a\ge256$ the 32nd-power
support bounds $2^{74a}$ and $2^{73a}$ allow the additional factor
$2^{6m}$ on the left. Multiplicativity and the dyadic bound on the lower
neighbor of an odd square then contradict any index at least 256.

The resulting theorem `seven_index_dichotomy_23_supports` reduces the
upper-square exceptions from 25 to 23. The pinned one-CPU, one-worker
check under the hard 4 GiB limit reports only the three standard
axioms. The 23 remaining supports each have an index whose weight
prevents this same argument even after allowing a rational coefficient.

### Large indices require many reversing factorials

[SevenReversingBudget.lean](SevenReversingBudget.lean) proves a common
bound for every upper side $x$ coprime to 6 with at most seven distinct
prime divisors. Only indices in
$\{21,22,23,24,25,26,27,28,29,30,35\}$ earn credit, and each earns at
most 11 units. For every $k\ge9$, an index $a\ge 2^k$ costs $(k-8)a$
units. The total cost is strictly less than the total credit. The
proof combines the certified small weights with $U_S(a!)^2\le2^{6a}$
and $a!\ge2^{(k-2)a}$ at $a\ge2^k$. The factorial estimate follows
by extending the bound across each successive dyadic block.

In particular, if any index reaches 23959250058849271936000 in the
exactly seven-prime case, the upper square has one of the 23 remaining
supports. For each such index $a$, the list must contain more than
$6a$ occurrences of the eleven reversing indices, and the lower
neighbor satisfies $v_2(y)>108a$. This uses $k=74$ and at least 18
powers of two in each reversing factorial. The pinned kernel check
reports only the three standard axioms. An upper bound on these
reversing multiplicities, or a joint valuation bound that contradicts
this requirement, is still needed.

### The high two-part and three-part belong to opposite square factors

[SevenSplitSigns.lean](SevenSplitSigns.lean) considers an upper square
$x=z^2$ coprime to 6 on at most seven primes, with lower neighbor
$y=(z-1)(z+1)$. If an index reaches 180, then $z\equiv5$ or $7\pmod{12}$.
Thus the factor of $y$ divisible by 4 and the factor divisible by 3
are different. In particular an upper fourth power on this support
has every index at most 179.

The weighted estimate at each factorial uses
$$
U_S(a!)^3\le \left(2^{v_2(a!)}3^{v_3(a!)}\right)^2a!.
$$
For $a\ge180$ the left gains a factor of 16. Below 180 the kernel
compares the seven largest possible prime-power weights with the right
side. If the two large valuation parts belonged to the same factor
$z\pm1$, their product would be at most $2(z+1)\le4z$; multiplying the
weighted estimates gives a strict contradiction. Both declarations
use only the three standard axioms under the pinned one-worker check.

For a tested complement prime \(q\in\{5,7,11,13,17,19,23\}\),
[SevenComplementSigns.lean](SevenComplementSigns.lean) certifies the
weight with fifth power on the supported part and sixth power on the
two-part times the \(q\)-part. The finite comparison still permits the
seven largest weights, regardless of \(q\). For \(a\ge180\), the 54
supports give \(U_S(a!)^{32}\le2^{80a}\). The bounds
\(2^{6a}\le a!\), \(63a\le64v_2(a!)+384\) and
\(a\le qv_q(a!)+22\), with \(2^q\le q^6\), supply the remaining
inequality with an extra factor 4096.

Every tested prime absent from the upper support puts its entire
power in the lower neighbor on the same factor as 3. The product of
these prime powers, the entire three-part and one factor of two
divides the corresponding factor \(z+1\) if \(z\equiv5\pmod{12}\),
or \(z-1\) if \(z\equiv7\pmod{12}\). The pinned one-worker replay
under the hard 4 GiB limit reports only the three standard axioms.

### A small complementary prime bounds the residual square indices

[SevenSeparatingPrime.lean](SevenSeparatingPrime.lean) proves
`index_lt_4073_on_residual_square`. Every one of the 23 residual
supports (S) admits a prime (q) from
({257,1013,1153,1193,1433,1637,3433,4073}) with (qequiv1pmod4),
(q
otin S), and (J(qmid p)=J(3mid p)) at every (pin S).
The kernel checks a separate finite mask for each prime, and checks
that the masks cover all 23 supports. Euler's criterion translates
the modular-power checks into the symbol equalities.

For (x=z^2) in one of these supports, an index at least 4073 puts
(q) in the lower neighbor (y=z^2-1). Hence (zequivpm1pmod q)
and (J(zmid q)=1), since (qequiv1pmod4). Quadratic reciprocity
and multiplication over the prime divisors of (z) instead give
(J(zmid q)=J(3mid z)=-1). The last equality uses the already
certified residues (zequiv5,7pmod{12}).

Together with the 23-support reduction, this gives
`seven_prime_absolute_index`. Whenever a neighbor (x>99) is
coprime to six and has exactly seven prime divisors, every index is
less than 23959250058849271936000. Both statements pass the pinned
kernel replay on one CPU with one worker and a hard 4 GiB
address-space cap, using only the three standard axioms.

## Remaining obstruction and provenance

The unresolved candidates have at least two distinct prime divisors on each side. If the odd neighbor is a product of powers of distinct primes, the two-adic valuation after adding or subtracting one depends on those primes jointly. The single-base lifting estimate above gives no upper bound for that valuation. The case of an odd side divisible by 3 with another prime remains. For an odd side coprime to 6 and above 99, the unresolved supports have at least seven prime divisors after applying the published smooth-neighbor bound. At seven primes, the newly bounded indices make both neighbors smooth over a fixed finite prime set. The remaining exact step for that case is to exclude the consecutive smooth pairs whose factorial indices lie below the bound. The branch with at least eight prime divisors and the branch whose odd side is divisible by 3 and another prime still need effective bounds.

The parent reduction establishes the prime-factorial divisibility condition, the $2^{13}$ condition, and the exclusion through $10^7$. A later reduction uses bounds for consecutive smooth integers and a CRT computation. Its accompanying research reports a gap-two search through $10^{159}$. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/31428) · [CRT reduction and computational bounds](https://github.com/lefttosolve2/open-math-agents/pull/86469) · [Luca and Najman on smooth neighbors](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf)

The general conjecture remains open unconditionally. Nair and Shorey derive Hickerson's conclusion under Baker's explicit $abc$ conjecture. The Lean lemmas here use the pinned Mathlib results for Legendre's formula, the two-adic lifting formula, and Bertrand's postulate. [Problem 373](https://www.erdosproblems.com/373) · [Nair and Shorey](https://doi.org/10.1016/j.jnt.2015.07.014)

## Verification

The source files compile with Lean 4.33.1 and the Mathlib revision pinned by formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Compile PrimePowerNeighbors before TwoPowerNeighbors, LargestPrime before RoughFactor, RoughFactor and TwoPowerNeighbors before ValuationBudget, ValuationBudget before ThreePrimeSupport, FactorialWeightCert and PrimePowerNeighbors before FactorialWeight, and FactorCount and FactorialResidues before FactorCountSieve. For the first six-prime support, compile SixPrimeGeneratorsCert and FactorialWeight before SixPrimeGenerators, then SixPrimeIndexBound. SixPrimePairCert imports SixPrimeGeneratorsCert. Compile SixPrimeModular after SixPrimeIndexBound and SixPrimePairCert, then SixPrimeSquare, SixPrimeDyadic and SixPrimeClosure in that order. SixPrimeSecondSupport and SupportSquare only require the extended FactorialWeight module. Compile ExceptionalDyadic after those and SixPrimeDyadic, then SixPrimeFourthSupport and SixPrimeThirdSupport. The latter also imports SixPrimeClosure. SevenPrimeSupport imports FactorialWeight. Compile SevenLargePrime after QuadraticRun and ExceptionalDyadic, and SevenPrimeBound after SevenLargePrime, SevenPrimeSupport and SixPrimeThirdSupport. SevenIndexSquare imports SevenPrimeBound. SevenFractionalWeight imports SevenIndexSquare. SevenReversingBudget imports SevenFractionalWeight. SevenSplitSigns imports SevenReversingBudget. SevenComplementSigns imports SevenSplitSigns. SevenSeparatingPrime imports SevenComplementSigns. Include their output directory on the Lean import path. A separate module imported the built files and printed the axioms of the classification and its two-prime-divisor consequence. The audit also imported the signed-pair and index-bound results, including the lower bound of three reversing occurrences, the absolute index cap and the implication from the published smooth-neighbor bound. These declarations and the two seven-prime bounds depend only on propext, Classical.choice, and Quot.sound. The finite enumerations are kernel reductions.
