# Which flag cycles can obstruct a global coloring?

For every proper global face coloring in the prime range, complementary middle blocks already have the same two available labels. Every bipartite ordinary component for a single label also contains the complements of its blocks, on the opposite side. Thus testing an antipodal edge against the parity of a path cannot give the first contradiction. The full H2 statement reduces exactly to ordinary flag edges, and then to one binary choice per bipartite single-label component.

## What global properness forces

Write `m=k−1` and let `d` color the rank-`m−1` faces of a `2m`-point set with `k+1=m+2` labels. Properness requires adjacent faces to have different labels. Let `U(A)` be the labels absent from the faces of a middle block `A`. Because its `m` faces are pairwise adjacent, exactly two labels are absent.

For each label `λ`, the corresponding faces form a Steiner system: each rank-`m−2` root extends in exactly one way to a face of that label. For two labels, the difference of their face-class indicators consequently has zero lower incidence at every proper rank. Inclusion–exclusion over the subsets of a middle block `A` cancels all terms below rank `m−1`. Rank `m` contributes zero, and the rank-`m−1` deletions contribute their signed face count with sign `(−1)^(m−1)`. Thus the signed count of faces inside `Aᶜ` is `(−1)^(m−1)` times that inside `A`. The registered range has odd `m`, so the signs agree. Each label occurs on at most one face inside a block; comparing an absent label to a present label proves `U(Aᶜ)=U(A)`. This proof of `proper_vacancies_complement` assumes only properness of `d`.

Keep the flag edges within blocks and between adjacent blocks carrying the same label. A bipartition of this ordinary flag graph gives two disjoint choices `f,g` of the vacant colors, and both are proper. In every star each choice uses exactly the palette omitting its common face color. For any fixed `λ` the difference between the `f=λ` and `g=λ` indicators therefore forms a signed middle-layer trade. The exact trace at empty intersection gives

```
[ f(Aᶜ)=λ ] − [ g(Aᶜ)=λ ] = (−1)^m ([ f(A)=λ ] − [ g(A)=λ ]).
```

Taking `λ=g(A)` forces `g(A)=f(Aᶜ)`. This holds for every individual bipartition. The Lean theorem `registered_iff_ordinary_obstruction` identifies H2 exactly with the claim that **for every proper lower-layer coloring the ordinary flag graph has no bipartition**. The antipodal edges of the preceding formulation impose no additional feasibility test.

## Each single-label component

Let `Hλ` be the ordinary Johnson graph induced by the blocks `A` with `λ∈U(A)`. If `T` is a rank-`m−1` face, the number of such blocks containing `T` is zero when `d(T)=λ` and exactly two otherwise. For the latter case, each deletion `T\{y}` has a unique extension of color `λ` obtained by adding a point outside `T`. These `m−1` points are distinct, and the remaining two of the `m+1` outside points are precisely the vacant extensions. This is `vacant_star_count`.

A vacant block therefore has one neighbor for each of its `m` possible deletions. By the unconditional complement symmetry, each top clique also contains zero or two vacant blocks. Two different deletions cannot add the same new point, since the two resulting blocks and their common starting block would then occupy the same top clique. Thus the `m` neighbor exchanges give a bijection from the points of the block to those outside it. A Johnson triangle lies in a star or a top, so a nonbipartite `Hλ` has an odd cycle of length at least five.

Every bipartite connected component `C` of `Hλ` splits into a signed trade: a star meeting the component contains two adjacent members of opposite sides. The same empty-intersection identity gives `Aᶜ∈C` on the other side for every `A∈C`. In particular a path from `A` to `Aᶜ` exists inside this component, and every such path has odd length. The trade support bound gives `|C|≥2^m`. These conclusions in `vacant_component_obstruction` apply independently of whether other components can be oriented.

Fix any ground point `x`. The two sides have equal populations through `x` by trade balance on singletons. Complement exchanges the sides and interchanges containing and avoiding `x`. Therefore **exactly one quarter of `C` is on any prescribed side and contains `x`**. This more precise parity statement is `component_point_quarter`.

## The remaining sign equations

If one of the graphs `Hλ` has an odd cycle, it is already an ordinary flag obstruction. Otherwise choose one bipartition of each component as a reference. Write `b(C,A)` for the reference bit at a block in component `C`. Each alternative bipartition of `C` differs by a single flip bit `t(C)`.

For an antipodal pair of blocks `A,Aᶜ` with vacant colors `λ,μ`, let `C,D` be the corresponding components. Both blocks give the same equation

```
t(C) xor t(D) = 1 xor b(C,A) xor b(D,A).
```

Thus the pair contributes one edge to a multigraph on the components. The equations are necessary and sufficient for a global lift by `witness_iff_component_phases`. Their right sides must sum to zero modulo two along every cycle. In particular, two edges coupling the same two components must have the same right side; their two antipodal pairs can be arbitrarily far apart. This is `parallel_couplings_agree`.

One natural global parity test always succeeds. Represent every antipodal pair by the member containing `x`. In the component multigraph vertex `C` has degree `|C|/2`, which is even, and exactly `|C|/4` of its incidences have reference bit one. In any whole connected part of the multigraph with `E` edges, summing all right sides gives `E` plus the total number of one-bits, modulo two. The latter number is half the sum of the degrees, hence also `E`. The total is zero. Smaller cycles and pairs of parallel edges can still have inconsistent signs.

## Forced repetitions at k=16

Each lower-layer color occurs on 8,554,275 of the 145,422,675 faces. Every such face belongs to 16 middle blocks, and a block contains at most one face of that color. Consequently every `Hλ` contains exactly 18,249,120 of the 155,117,520 middle blocks. The minimum size 32,768 gives **at most 556 nonempty bipartite components per color**. Lean checks the exact population and this packing bound for any pairwise disjoint nonempty bipartite families using `vacancy_volume_16` and `bipartite_component_count_16`.

If all single-label graphs are bipartite, there are at most 9,452 flip bits. The 77,558,760 antipodal pairs couple at most `binom(17,2)·556² = 42,042,496` distinct pairs of components. **At least 35,516,264 edge occurrences repeat an earlier component pair.** For some pair of labels there are at least `77,558,760/136 = 570,285` occurrences and at least `570,285−556² = 261,149` repetitions. A global lift requires consistent signs on all of them. The counting argument alone allows repeated signs to agree. H2 still requires proving that some component or some cycle is inconsistent for every permissible `d`.

The middle-layer signed trade identity and its minimum support bound are reused from the upstream formalization. The general connection between clique bitrades and bipartite induced graphs appears in [Krotov, Mogilnykh and Potapov, *To the theory of q-ary Steiner and other-type trades*](https://www.sciencedirect.com/science/article/pii/S0012365X15004008). The flag reduction, the one-quarter count in this setting and the numerical constraints above are proved or derived here for the registered two-point problem.

Lean 4.33.1 replayed all 16 research modules with the pinned Mathlib, one worker on CPU 8 and a hard 4 GiB address-space limit. All 50 axiom reports use only standard axioms. The earlier integer edge and moment certificates also pass. The repeated-edge counts are pigeonhole consequences of the kernel-checked component bound.
