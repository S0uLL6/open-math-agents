# Perfect matchings and genuine vacancy components

At the first parameter of the registered H2, **every nonempty bipartite component of a single vacancy color contains at least 49,152 blocks**. Every root in it has at least 8,192 partners whose component sign differs from the prediction by Johnson-distance parity. Both statements hold for every proper global face map, before imposing a lift. An individual signed trade can attain 32,768 blocks. The missing face labels rule out that case here.

## A matching test for a global face coloring

Partition the 30 points into 15 pairs. For a face of size 14, let $h$ be its number of complete pairs. For a fixed face color $\lambda$, let $Z$ count its faces with $h=0$ and $U$ its faces with $h=7$. Then

$$Z+U=14{,}835,\qquad 8{,}400\le Z\le14{,}835.$$

Indeed, every 13-set lies in exactly one face of each color. The same incidence descent gives $\binom{30-j}{14-j}/17$ occurrences of each color through any fixed $j$-set for $j\le13$. Summing over choices of $i$ complete pairs, the moments $M_i=\sum_{d(T)=\lambda}\binom{h(T)}i$ for $i=0,\ldots,6$ are

| $i$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $M_i$ | 8,554,275 | 26,842,725 | 32,807,775 | 19,684,665 | 5,990,985 | 855,855 | 45,045 |

The alternating sum equals $Z+U$ since $0\le h\le7$. A face counted by $U$ is determined by seven indices, so $U\le\binom{15}7=6{,}435$. Each of the $Z$ partial transversals extends to two full transversals. Properness gives at most one face of the fixed color in a full transversal. Of the $2^{15}$ transversals, the number vacant for this label is therefore $32{,}768-2Z=3{,}098+2U$, between 3,098 and 15,968. The kernel proves the moment identity, bounds on $Z$, existence of a transversal extending an $h=0$ face, and exclusion of every fully vacant matching cube. The last occupancy interval uses the elementary two-extension count. [MatchingFaces.lean](MatchingFaces.lean)

## From a signed trade to a genuine component

For a root $A$ of a bipartite vacancy component $Q$, predict its sign at $B\in Q$ by changing the root sign according to the parity of $15-|A\cap B|$. On each exact intersection trace the number of correct predictions exceeds the number of errors by one. Consequently every root has exactly $(|Q|-32{,}768)/2$ errors. At the minimum, exchanging a point $x$ of the root for its unique neighbor mate $y$ forces every block of $Q$ to contain exactly one of $x,y$. Otherwise that block would be at equal distance from oppositely signed neighboring roots. The 15 partners are distinct. The family fills the entire matching cube. The preceding matching test excludes it. [DistanceParity.lean](DistanceParity.lean) · [MinimumCubes.lean](MinimumCubes.lean)

The next size bound also has a proof inside Lean. If an exchange fails the partner rule at even one block, some block or its complement contains both exchanged points. A nonempty two-point section contains at least $2^{13}$ members, since the section realizes all traces on the other 13 points of that block. Their complements supply another $2^{13}$ members containing neither point. Every one is a distance error for at least one of the two adjacent roots. The sum of the roots' error counts is $|Q|-32{,}768$, hence $|Q|\ge49{,}152$. If every exchange obeys the partner rule, the cube argument applies. Thus the component floor and the consequent bound of 371 disjoint components per label are independent of any external spectrum theorem. [VolumeGap.lean](VolumeGap.lean) · [MatchingFaces.lean](MatchingFaces.lean)

A deeper numerical corollary uses the published spectrum. The total vacancy population 18,249,120 has residue 32 modulo 64. Every full component partition therefore has a member of size at least 65,504, since all smaller allowed support sizes below 65,536 are divisible by 64. Each of its roots has at least 16,368 distance errors. Together with the 49,152 floor this gives at most **370** components in a partition. The kernel proves the residue and arithmetic implications with the deeper spectrum explicitly assumed. [MatchingIntersections.lean](MatchingIntersections.lean) · [Krotov, *On the gaps of the spectrum of volumes of trades*](https://arxiv.org/abs/1811.00015)

## Repeated pairs and three interacting trades

On the intersection of two components with fixed signs, agreement of their relative signs at $A,B$ is equivalent to their distance-error indicators agreeing on $(A,B)$. Each stratum of a fixed relative sign is complement-invariant. Every odd-order point-parity probe therefore cuts each such stratum exactly in half. For two points, the 00 and 11 populations match, as do 01 and 10. Two minimum trades always have consistent relative signs across their entire intersection. [OverlapPoints.lean](OverlapPoints.lean) · [DistanceParity.lean](DistanceParity.lean)

For three minimum trades on distinct labels, choose blocks $A,B,C$ at the three pairwise couplings. A global orientation forces the sum of their three Johnson distances to be odd. This perimeter also equals $|A\cup B\cup C|-|A\cap B\cap C|$. The three compulsory sign changes at coupling blocks account for the parity. The criterion is proved for arbitrary admissible rank. At $k=16$ the matching test already excludes the minimum components themselves. [MinimumTriangles.lean](MinimumTriangles.lean)

The finite certificate realizes two configurations of three genuine minimum Steiner trades on 30 points. Their supports are the transversals of three matchings. Both have constant relative signs on every pairwise overlap, no triple overlap and complement balance. Each sign covers precisely the same 245,760 occupied 14-faces exactly once.

| Configuration | Union of supports | Repeated antipodal couplings per pair | Representative perimeter | Joint orientation |
|---|---:|---:|---:|---|
| Three pairings on four points, with 13 common pairs | 49,152 | 8,192 | 3 | Exists |
| Three pairings on six points, with 12 common pairs | 73,728 | 4,096 | 4 | Impossible |

These are trades on actual 15-subsets. The matching test proves that neither triple can occur as three whole vacancy components of one global proper face map at $k=16$. The examples identify the limitation of reasoning from repetitions and local trade equations alone. The checker verifies all occupied faces, checks the signs of every shared block, and tries all eight orientations. [check_trade_intersections.py](check_trade_intersections.py)

## General odd middle rank

The same matching obstruction admits a counting proof in all odd middle ranks $m=2r+1\ge5$. There are $m$ matched pairs, faces have rank $m-1$, and there are $m+2$ labels. Let $Z_i$ and $U_i$ count the two extreme kinds of faces of color $i$, with zero or $r$ complete pairs. The proper face coloring has equal incidence counts on all subsets up to rank $m-2$. The sums $\sum_{d(T)=i}\binom{h(T)}j$ are therefore independent of $i$ when $j<r$. Alternating the equations gives the same value of $Z_i+(-1)^{r-1}U_i$ for every color. Consequently if one $Z_i$ were zero, every $Z_j$ would be at most $\binom mr$. Their sum is $m2^{m-1}$, since a partial transversal omits one pair. Meanwhile the two central and the two adjacent binomial coefficients give $2^m\ge3\binom mr$: each adjacent coefficient is $r/(r+2)$ times the central one and $r\ge2$. Hence $m2^{m-1}>(m+2)\binom mr$ for $m>4$, a contradiction. Thus each color occurs on a partial transversal for every matching throughout the registered range. The kernel proves the all-rank matching calculation in [GeneralMatchingFaces.lean](GeneralMatchingFaces.lean). The formal count constructs all choices of one point from each pair except a prescribed omitted pair and injects them into the color classes. This gives the required lower bound on their total. The adjacent binomial coefficients in the lower half of Pascal’s row suffice for the same contradiction.

The generic minimum classification in [MinimumCubes.lean](MinimumCubes.lean) and the generic first gap in [VolumeGap.lean](VolumeGap.lean) now give **at least $6·2^{k-3}$ blocks** in every nonempty bipartite vacancy component throughout the registered range, for $k≥16$ with odd $k+1$. The error-row identity then gives **at least $2^{k-3}$ sign disagreements at each root**, relative to Johnson-distance parity. At $k=16$ these bounds are 49,152 and 8,192. The remaining step is to prove an inconsistent signed cycle across components satisfying these bounds, or rule out those larger components themselves.

Hwang's minimum trade structure theorem and the known simple-trade spectrum predate this work. The kernel arguments specialize the minimum classification and the first gap directly from vacancy exchanges and the upstream trace inversion. The full H2 remains open. A coloring could have only larger components while satisfying their simultaneous sign constraints. [Hwang, *On the structure of (v,k,t) trades*](https://doi.org/10.1016/0378-3758(86)90131-X) · [Ghorbani, Kamali, Khosrovshahi and Krotov, *On the volumes and affine types of trades*](https://arxiv.org/abs/1810.02296)

Lean 4.33.1 replayed all 23 research modules against the pinned Mathlib, on CPU 8 with one worker and a hard 4 GiB address-space limit. All 82 axiom reports use only standard axioms. The three integer certificates for edge flags, pair moments and intersections also passed under the same resource bound.

## Excluding the first-gap volume at k=16

The size 49,152 is impossible for any genuine bipartite vacancy family at
the first registered parameter. The kernel now gives **at least 49,156
blocks** and **at least 8,194 distance-parity errors at each root**. The
divisibility of the size by four supplies the last numerical increment.

At a root A the unique exchanges match its fifteen points with the fifteen
outside points. Two exchanges cannot add the same point, since their blocks
and A would then have three complementary extensions in the same vacancy
star. Across an exchange, the two error rows differ exactly on blocks
containing both exchanged points or neither. At size 49,152 every error
row has 8,192 entries. If an exchange has any coincidence, its coincidence
set contains at least 16,384 blocks by the two-point section bound.
Equality follows, so every error at A coincides on each defective pair,
and the section containing both endpoints of any defective pair has exactly
8,192 blocks.

In a section attaining that minimum, the traces on the chosen section
block away from the two fixed points give a bijection with a powerset.
Suppose one error block contains both points of three defective pairs.
Inside the section of the first pair, half the traces coincide on the
second pair. This half is exactly the error row restricted to the section:
it contains all those errors by saturation, and exactly half of the errors
of A lie in that section by complement symmetry. The same holds for the
third pair. A trace containing one endpoint of the third pair and neither
endpoint of the second contradicts the asserted equality of coincidence
sets. Thus an error contains both points of at most two defective pairs.
Every error coincides on all defective pairs. Since it has fifteen points,
it contains neither point of just as many pairs as it contains both. This
bounds the defective degree at A by four.

The coincidence sets for those four exchanges have total size at most
65,536. Every nontransversal is counted at least twice in this total.
The component would therefore contain at least
49,152 − 65,536/2 = 16,384 transversals. For any matching, at least 8,400
partial transversals have the fixed face color. Each extends in two ways,
and no full transversal extends two distinct faces of that color.
The kernel verifies the competing upper bound of 32,768 − 2·8,400 = 15,968
vacant transversals, giving the contradiction.

This proof uses the explicit face moments at k=16. The previous bound for
larger ranks still holds. The exact H2 remains open, with the missing
statement that larger single-label components or their mixed couplings
force an inconsistent signed cycle. The changed proofs were replayed in
Lean 4.33.1 with the pinned dependencies, one CPU and one worker and a hard
4 GiB address-space limit. The axiom audits report only propext,
Classical.choice and Quot.sound.

## Excluding an interval above the first gap

At $k=16$, every nonempty bipartite vacancy family has at least
**50,520 blocks**. Its error row at each root has at least **8,876 blocks**.
The argument below excludes every size from 49,152 through 50,516, and
the component size is divisible by four.

Write $|Q|=49{,}152+\delta$ and let $E$ be the error row at a root $A$.
For a defective pair of the root's exchange matching, the coincidence
set is the symmetric difference of the error rows at the two exchanged
roots. The rows have the same size. Each owns half of that coincidence
set, giving at least 8,192 coincident entries in $E$. At most
$\delta/2$ entries of $E$ split the pair, and the full coincidence
set has size at most $16{,}384+\delta$.

Suppose a block contains both points of three matched pairs $P_1,P_2,P_3$.
Let $S$ be the section of $Q$ containing $P_1$, and let $D$ be the
members of $S$ that coincide on $P_2$. Complement symmetry gives
$|S|\le 8{,}192+\delta/2$ and $|E\cap S|\ge 4{,}096$.
Counting the two exact splitting patterns of $P_2$ on the chosen
block gives at least 4,096 members of $S\setminus D$. Consequently
$|D\setminus E|\le\delta$. The four patterns on the three pairs
with $P_1$ present, $P_2$ coincident and $P_3$ split give at least
2,048 members of $D$ splitting $P_3$. Members of $E$ account for
at most $\delta/2$ of them. This contradicts $\delta\le1{,}364$.
The lower bounds on pattern populations follow from the surjection
onto traces on the chosen block after fixing the specified pairs.

Every block thus coincides on at most four matched pairs, since the
number of pairs entirely present equals the number entirely absent.
Each defective pair already has at least 8,192 coincidences in $E$,
so at most four pairs are defective. With at most three defective pairs,
the resulting upper bound on nontransversals contradicts the maximum
of 15,968 vacant transversals. With four defective pairs the error row
has at least 32,768 incidences with coincident pairs. Each entry has at
most two coincidences except those with all four, so at least
$8{,}192-\delta/2$ entries have four. Counting these entries twice
among the nontransversals gives the same contradiction.

[StableGap.lean](StableGap.lean) proves both bounds and the resulting
packing limit of 361 pairwise disjoint bipartite components per label.
Lean 4.33.1 replayed the updated modules against the pinned dependencies
using one worker on CPU 5 and a hard 4 GiB address-space limit. All axiom
reports use only propext, Classical.choice and Quot.sound. A simultaneous orientation of the remaining larger
components remains unresolved, including at the first parameter.
