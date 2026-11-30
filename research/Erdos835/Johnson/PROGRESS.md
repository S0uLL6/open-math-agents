# Erdős 835. Two colors on each link

The [registered H2](https://lefttosolve.com/p/Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2) asks for the nonexistence of a pair of maps `c,d` for every `k ≥ 16` with `k+1` prime. The maps are defined on subsets of a set of size `2k−2`. On subsets `S` of size `k−1`, `c` is a proper Johnson coloring and `c(S) ≠ c(Sᶜ)`. For each `(k−2)`-subset `T`, both `c(S)` and `c(Sᶜ)` omit `d(T)` on the supersets `S` of `T` of size `k−1`.

## Equivalent formulation

Fix a `(k−3)`-subset `R`. Its complement has `k+1` points. Index the rows and columns of two square tables by those points. For distinct `x,y`, set their entries to `c(R∪{x,y})` and `c((R∪{x,y})ᶜ)`. Put `d(R∪{x})` on the diagonal of both tables. Each table is symmetric and every row contains all colors exactly once. The two tables disagree at every off-diagonal position.

`witness_iff_links` proves that this condition on the tables for **all** roots `R`, evaluated from the **same** maps `c,d`, is equivalent to the three original conditions for each `k ≥ 3`. To recover the coloring constraints, remove one point `x` from a `(k−2)`-subset `T`. In the link rooted at `T\{x}`, row `x` contains the colors of all one-point extensions of `T` and has common diagonal `d(T)`. Two adjacent middle-layer blocks appear in one such row, namely a row based at their intersection. `registered_iff_link_obstruction` carries the equivalence through the original prime and size quantifiers.

## The first prime

At `k = 16` the link has order 17. `local17` constructs two symmetric Latin squares on the residues modulo 17 with the identity diagonal and distinct entries everywhere off that diagonal. The first table is the midpoint map `L(x,y) = x+9(y−x)`. For the second, translate these eight pairs modulo 17 and color each translated pair by its translation parameter.

```
(1,2) (3,5) (4,9) (6,12) (7,14) (8,16) (10,13) (11,15)
```

The points in the eight pairs are the 16 nonzero residues. Their differences up to sign use each of `1,…,8` exactly once, and none of their sums is zero. A translate therefore misses its label and never agrees with the midpoint color on an edge. The Lean proof checks the offset permutation, the symmetry identity and every nonzero offset directly in the kernel.

`realize_link` shows that any such pair of tables at one nonempty root extends to two total maps on the original subsets. A block containing the root lies outside the family of complements of blocks containing it, and a two-point extension identifies its outside pair up to transposition. These facts make the partial assignments single-valued. In particular, `single_root_16` proves for **every** prescribed 13-subset of 30 points that two total maps on subsets realize all link requirements there.

## Fourteen overlapping roots

`star_family_16` constructs one pair of total maps for **all fourteen** roots obtained by removing one point from a fixed 14-subset `T` of the 30 points. The result holds for every choice of `T`. Give each of the 16 exterior points its own label and assign one common special label to every point in `T`. At the root `T\{z}`, the 17 outside points now have distinct labels. A block containing this root has one or two exterior points. The exterior label set and its required cardinality determine the two table indices, including whether the special label occurs. The same description recovers the diagonal. Upper blocks contain at least 13 points of `T`, while their complements contain at most one, so both colors can be consistently assigned. These prescriptions are independent of `z` and hence agree across all fourteen links.

## Global signed distance distribution

Set `m=k−1`. For any label `l`, let `F` be its color class on the middle layer and `G` its image under complementation. At each `(m−1)`-face `T` the number of extensions in each family is zero when `l=d(T)`, and one otherwise. `color_trade` shows that the two extension counts agree through *every* smaller face, including the empty face.

`signed_shell` proves the following identity for every middle-layer center `A` and distance `0 ≤ i ≤ m`. The difference between the numbers of `F` and `G` blocks at Johnson distance `i` is

`(−1)^i · binom(m,i) · ([c(A)=l]−[c(Aᶜ)=l])`.

The proof applies the existing trace inversion to this specific pair of classes and sums over the `binom(m,i)` possible intersections. `min_color_volume` gives `|F| ≥ 2^(m−1)` whenever the label occurs. The general inversion and minimum-support proof already appear as `trade_trace` and `steiner_trade_size` in [another merged branch of problem 835](https://github.com/lefttosolve2/open-math-agents/blob/5d836d83b4a4b34e9464c347cad17f711955ad86/reductions/Erdos835.erdos_835.variants.johnson.R2.H1.R1.H1.R1.lean). This application reuses them. In the trade literature the minimum-volume theorem is classical. See [Ghorbani, Kamali, Khosrovshahi and Krotov, *On the Volumes and Affine Types of Trades*](https://doi.org/10.37236/8367).

## Absolute populations on every trace

When `p=k+1` is odd, each label occurs as the common missing color exactly once among the one-point extensions of an `(m−2)`-face. A double count gives `2 · #{B ∈ F : R ⊆ B} = k` for every such face `R`. By descent all colors cover smaller faces equally often. In particular **every label occurs exactly `binom(2m,m)/p` times**. The kernel evaluates `exact_color_volume_16` to the requirement of **9,124,560 blocks of each of the 17 colors** at the first parameter.

For a finer restriction, fix a middle-layer block `A`, a subset `I ⊆ A`, and put `u=|A\I|`. The distinguished label set is

`L(A,I) = {c(A)} ∪ {d(A\{x}) : x ∈ A\I}`.

These are `u+1` distinct labels. Let `Nλ(A,I)` count the blocks of color `λ` whose intersection with `A` is exactly `I`. `trace_quota_indicator` proves

`p · Nλ(A,I) = binom(m,u) + (−1)^u · (p · [λ ∈ L(A,I)] − (u+1))`.

Thus all the individual color populations on this fiber are determined by its size and the labeled faces of its center. The difference between the two allowed counts is exactly one whenever both label groups occur. The proof subtracts the two colors' inclusion–exclusion sums. All faces of codimension at least two cancel. The center and its one-point deletions give the surviving terms. Summation over colors then determines each unsigned count. These statements concern the reduced block layer and its missing labels; the existing full-layer trace formulas and general Steiner trade identities are reused in the argument.

## Unsigned distance distribution

For distance `i` from any center `A`, write `C=binom(m,i)` and `D=binom(m−1,m−i)`. Let `Hλ(i)` be the number of blocks of color `λ` at that distance, let `a=[c(A)=λ]`, and let `e=[λ differs from both c(A) and c(Aᶜ)]`. Summing the exact trace quotas gives

`p Hλ(i) = C² + (−1)^i · (p(Ca+De) − C(i+1))`.

`unsigned_shell` covers all distances from zero through `m`. `neighbor_color_count` specializes it to distance one. The color of `A` occurs on zero neighbors, the color of `Aᶜ` occurs on `m` neighbors, and each other color occurs on `m−1` neighbors. In particular the counts at `k=16` are 0, 15 and 14, respectively, on a neighborhood of size 225.

The single-fiber integrality test is consistent with every prime in the permitted range. In the field with `p` elements, `(1+x)^p=1+x^p`, so through degree `p−2` the polynomial `(1+x)^{p−2}` has the same coefficients as `(1+x)^{-2}`. Consequently `binom(p−2,u) ≡ (−1)^u(u+1) mod p`, exactly the congruence in the trace quota. This modular observation explains why integrality alone leaves the compatibility of different centers unresolved.

## Scope and sources

The first admissible parameter passes all the link constraints around the 13-subsets of any one 14-set, with a choice of maps depending on that 14-set. There are 119,759,850 different 13-subsets of the 30 points. The outstanding requirement at `k=16` is to exclude one common pair of maps for all these roots, and H2 also asks for every larger prime in range. The exact H2 remains open. There is no upstream proof submission from this work.

The project's [parent reduction, PR 37221](https://github.com/lefttosolve2/open-math-agents/pull/37221) already proves `missing_is_proper`, `restore_two_points` and `two_point_iff`. [Ma and Tang](https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf) handle composite `k+1`. The [discussion of Erdős 835](https://www.erdosproblems.com/forum/thread/835) records separate finite-design exclusions for `k=10,12`. The open [PR 95162](https://github.com/lefttosolve2/open-math-agents/pull/95162) belongs to the finite sibling H1. The tables above implement standard cyclic starter ideas. See [Linja-aho and Östergård, *Classification of Starters*](https://combinatorialpress.com/jcmcc-articles/volume-075/classification-of-starters/) for context. This work makes no priority claim about starters.

## Verification

Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Local Lean used CPU 8, one worker, and hard and soft address-space bounds of 4294967296 bytes. `witness_iff_links`, `local17`, `realize_link`, `single_root_16`, `star_family_16` and `registered_iff_link_obstruction` depend exactly on `propext`, `Classical.choice` and `Quot.sound`. The bridge was checked against the exact H2 declaration extracted from the upstream parent Git blob `3d4aefc5865c58cba14c8a254a6752600012097e`. Its SHA-256, excluding the trailing line break, is `82b2e0b5e93bab09232ad9ad601f6dd3896e0318179ec92b05468410f18a04c2`. It matches the desk statement. Full parent-reduction bodies were outside this signature replay.

The global signed calculation was checked by replaying the complete upstream proof bodies from `extension_count` through `steiner_trade_size` in Git blob `5d8be785205747576b6ef5db4c5758a4decd137d`. The same one-CPU/4-GiB limits apply. The four axiom reports for `face_color_count`, `color_trade`, `signed_shell` and `min_color_volume` contain only the three standard axioms listed above.

For the unsigned formulas we also replayed the original `missing_is_proper` proof and its matching-parity helpers in blob `3d4aefc5865c58cba14c8a254a6752600012097e`, and the original `trace_size` proof in blob `f7019fd08b6e9f76f883eff92ed0ea0e41c4f1cc`. Every axiom report in `Spectrum.lean`, `TraceQuota.lean` and `TraceColors.lean` also reports the same three standard axioms.

Both assertions in `Distance.lean` were kernel-checked with the same resource limits and axiom set.

## Ordered pairs of complementary colors

At `k=16`, the ordered pair `(c(A),c(Aᶜ))` gives 272 possible types. At distances one and two, the aggregate type-to-type transition tables have an explicit integral solution satisfying the color quotas, complement and exchange symmetries, forced parities and the positive-semidefinite second-moment constraint for all functions of the joint type. The fully color-symmetric choice already fails parity; four cycles of labels break that symmetry. The [construction and verification](PAIR_MOMENTS.md) give the matrices and the integer checker. These conditions leave the existence of a coloring unresolved.

## Exact lifting criterion and a common-edge obstruction

For fixed face data `d`, the two colors available on each block can be recovered from its faces. A compatible coloring exists exactly when these lists have size two, agree on antipodes and their incidence graph is bipartite. A seven-cycle already excludes a pattern on two triangles through a common edge. At `k=16` a single proper partial coloring of all 632 faces below the two cliques and their complements exhibits this obstruction even though each 16-block clique lifts separately. The [proof and explicit finite certificate](EDGE_FLAGS.md) identify every face and every mandatory incompatibility.

## Antipodal parity and mixed components

For every proper global face map, complementary blocks have the same vacant labels. In any bipartite single-label component, those blocks already belong to the same component and have opposite sides. The registered obstruction reduces to the ordinary graph and then to one sign bit per single-label component. At `k=16` there are at most 556 such components per label, forcing at least 35,516,264 repeated component-pair incidences if all label graphs are bipartite. Global orientability forces their signs to agree. Summing all incidences in one mixed connected part always gives even parity. The [structural reduction](ANTIPODES.md) gives the formal statements, counts and remaining condition.

## Perfect-matching obstruction

For every proper global face map at $k=16$, every matching of the ground points into 15 pairs, and every face color, at least 8,400 faces of that color use each pair at most once. A completely vacant matching cube is therefore impossible. Every nonempty bipartite vacancy component has at least 49,152 blocks, and every root has at least 8,192 partners that disagree with the ambient-distance sign. The [proofs, finite certificates and general counting argument](TRADE_INTERSECTIONS.md) distinguish a genuine global face coloring from triples of signed trades that satisfy all repeated-pair tests. The registered H2 is still open.


## All registered prime parameters

The kernel extends the matching-face argument from $k=16$ to every $k≥16$ with odd $k+1$. Every label occurs on a partial transversal of every perfect matching. This excludes minimum matching-cube vacancy components and forces at least $6·2^{k-3}$ blocks in every nonempty bipartite single-label vacancy component. Every root then has at least $2^{k-3}$ sign disagreements with ambient Johnson-distance parity. The exact remaining obstruction is to rule out a simultaneous orientation of the larger components. See [the counting argument](TRADE_INTERSECTIONS.md#general-odd-middle-rank).

## The first-gap volume is excluded at k=16

At the first parameter, Lean now excludes exactly 49,152 blocks in any
genuine bipartite single-label vacancy family. The unconditional floor
improves to 49,156 blocks, with at least 8,194 ambient-distance sign errors
at each root. The proof compares the at most four defective exchanges at
this hypothetical size with an independently checked bound of 15,968
vacant transversals per matching. The
[counting argument](TRADE_INTERSECTIONS.md#excluding-the-first-gap-volume-at-k16)
gives the exact obstruction. Higher ranks and a contradiction for larger
components remain open.

## A whole interval of volumes is excluded at k=16

Quantitative coincidence counts exclude every low-volume candidate
through 50,516. Every nonempty bipartite single-label vacancy family
now has at least 50,520 blocks and at least 8,876 distance-parity errors
at each root. The key bound counts 2,048 realized traces in any occupied
section that contain the first matched pair, coincide on the second,
and split the third. Near the previous gap the discrepancy budget cannot
account for those traces. See
[the counting argument](TRADE_INTERSECTIONS.md#excluding-an-interval-above-the-first-gap).
Each color therefore has at most 361 disjoint bipartite vacancy
components. At the first parameter, a concrete sufficient next lemma
is that any proper face map with all single-label components bipartite
has two antipodal couplings of the same component pair with different
relative signs. The size and trace counts do not prove that statement.
The registered H2 also requires every larger prime parameter.

## Dividing the section error budget by complement symmetry

The first-rank floor rises to 51,200 blocks, with at least 9,216
distance-parity errors at each root and at most 356 pairwise disjoint
components per label. The part of an error row splitting a given
matched pair is itself complement-invariant. In a section containing
both points of a different pair, at most half of those errors remain.
Thus each splitting loss in the section costs at most δ/4 when the
component size is 49,152+δ.

The section containing the first of three doubled pairs has size at
most 8,192+δ/2. At least 4,096 of its members split the second pair.
At least 2,048 more coincide on the second and split the third.
These two disjoint groups leave at most 2,048+δ/2 section members
coinciding on both pairs. The section needs at least 4,096 errors and
loses at most δ/4 of them to splitting each pair. Three doubled
pairs therefore require δ≥2,048. Below this threshold the earlier
exchange count and matching cap exclude the whole component.

Lean checked the improved floor, error count, defective-degree bound
and component packing in the pinned setup, with one CPU and one worker
under the hard 4 GiB limit. Their axiom reports contain only the three
standard axioms. The remaining obstruction is a mixed sign cycle or
an exclusion of the larger components.

## Rigid pairs force a highly defective component of each color

Call a pair in a matching of a root to its complement rigid if every
block of the component contains exactly one endpoint. The vacancy-star
exchange at the present endpoint must introduce the other endpoint.
The resulting involution preserves the component and toggles its bit
on this pair, while it preserves membership bits on every disjoint
pair. Induction on the rigid positions shows that r such positions
force the component size to be divisible by 2^r. A root with d
defective positions therefore gives the divisor 2^(k−1−d).

At k=16, Lean constructs the partition of a label's vacancies into
actual path components. The total 18,249,120 is 32 modulo 64. Whenever
the vacancy graph of the label is bipartite, at least one of its
components therefore has at least ten defective pairs at every root,
for every perfect matching between that root and its complement.
This conclusion uses the congruence and the independent point
exchanges. It has no spectrum premise.

The next local target is a simultaneous section estimate for a block
doubling five defective pairs in this forced component. The resulting
constraints would have to imply inconsistent signs on repeated mixed
couplings, or rule out the purported component, to close this rank.
The registered H2 also includes the larger prime parameters.

The three declarations in `RigidPairs.lean` passed pinned Lean with
one CPU, one worker and the hard 4 GiB address-space cap. All axiom
reports contain only propext, Classical.choice and Quot.sound.
