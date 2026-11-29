# Joint colors on a block and its complement

At the first admissible parameter, the joint color counts at distances one and two satisfy an integer matrix relaxation with a feasible solution. This includes a positive semidefinite constraint for every real function of the ordered color pair. The construction below specifies all entries. The distance tables count ordered pairs of blocks in aggregate. Their feasibility leaves open the existence of a single actual coloring, as required to settle H2.

## Constraints imposed by a coloring

Let `p=17`, `m=15`, and let the vertices be the 15-subsets of a fixed 30-set. A block `A` has type `τ=(c(A),c(Aᶜ))`. There are 272 possible ordered types, since the two labels must differ. Write `τ*` for its reversal, `nτ` for its population, and `Tᵣ(τ,υ)` for the number of ordered vertex pairs of these types at Johnson distance `r`. Each coordinate of the type takes each color on exactly 9,124,560 vertices.

Swapping the two blocks makes each table symmetric. Complementing both blocks reverses both types and preserves distance. For `0<r<15`, each diagonal cell is even by swapping its blocks. A cell from `τ` to `τ*` is even under the involution `(A,B) ↦ (Bᶜ,Aᶜ)`, whose fixed points have distance 15. The Lean theorem `reverse_cell_even` proves the latter parity for every rank `m` on a ground set of size `2m`, at every distance `r<m`. Complementing the target identifies each entry at distance `15-r` with an entry at distance `r` and reversed target type.

Fix a row with source type `(i,j)`. The neighbor counts for first-coordinate labels `i, j` and any other individual label are respectively `0, 15, 14` at distance one and `735, 630, 644` at distance two. These follow from the kernel-checked `unsigned_shell` and must be multiplied by the source population for aggregate counts. For the second coordinate the roles of `i,j` are reversed.

Let `X` be the block-by-type indicator matrix. With `Aᵣ` the Johnson distance-r matrix, `D=XᵀX=diag(nτ)` and `Tᵣ=XᵀAᵣX`. The number of two-step walks between identical vertices is 225. If two blocks differ by one exchange, 14 common neighbors contain their intersection and add an element outside their union. Another 14 omit one common element from the union. If they differ by two exchanges, each common neighbor chooses one of the two differing elements from each block, giving four. No pair at greater distance has a common neighbor. Consequently

```
A₁² = 225 I + 28 A₁ + 4 A₂,
K = 225 D + 28 T₁ + 4 T₂ − T₁ D⁻¹ T₁
  = Xᵀ A₁ (I − X D⁻¹ Xᵀ) A₁ X.
```

Restrict the inverse to the occupied types. The middle factor is an orthogonal projection, so `K` is positive semidefinite. The coordinate-color indicator vectors are in its kernel because their neighbor sums are constant on each type. This tests arbitrary linear combinations of the 272 types. Individual blocks of the same source type may have different joint neighbor-type counts.

## The fully symmetric choice fails parity

An array invariant under every permutation of the 17 color labels would give each ordered type population 570,285. Nonzero distance-one entries can then have only three values. Let `U` be the reversed-type count, `V` the count for exactly one crossed coordinate, and `W` the count for disjoint labels. The same-coordinate cells are zero by properness around the two complements. The first-coordinate marginals require

```
V + 14 W = 14 · 570285,
U + 15 V = 15 · 570285.
```

The first equation forces `V` even, and the second forces `U` odd. Reversed-type cells must be even. The arithmetic step is `uniform_pair_obstruction` in Lean. This obstruction uses full invariance under label permutations, an extra assumption on a candidate array. Integer averaging does not guarantee that invariance.

## A feasible integer array

Identify the colors with the residues modulo 17. Start every ordered type at population `n₀=570284`. On each of the four undirected Hamilton cycles of steps 1, 2, 3 and 4, add two to the population of each directed edge type. Each color has eight outgoing and eight incoming increased types. Hence each coordinate has the required color populations.

For each source/target type pair, start with the following table. A common coordinate is a matching first coordinate or matching second coordinate. A crossed coordinate is a match of the first coordinate with the second of the other type. The identical and reversed cases are listed separately.

| Distance | Identical | Reversed | One common coordinate | One crossed coordinate | Disjoint labels |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 536880 | 0 | 534492 | 532106 |
| 2 | 29220780 | 22176090 | 25995864 | 22473522 | 22770965 |

If the two types lie on the same selected Hamilton cycle, add twice the entry from this correction table. Types on one such cycle have equal or opposite modular steps.

| Distance | Identical | Equal steps, distinct types | Reversed | Opposite steps, other types |
| --- | ---: | ---: | ---: | ---: |
| 1 | 0 | 14 | 1 | 0 |
| 2 | 721 | 630 | 0 | 14 |

The integer checker evaluates every row of both tables. It checks both coordinate marginals, symmetry, complement reversal, parity, nonnegativity and capacity against the number of available pairs for the six distances 0, 1, 2, 13, 14 and 15 combined.

## Certificate for the second moment

Let `L=lcm(570284,570286)` and `H` be the span of the first- and second-coordinate color indicators. For a pair of types let `d` count matches in corresponding coordinates and `e` count matches in crossed coordinates. Set `C(τ,υ) = −17 + 256d + 16e`. This matrix is symmetric, and each column belongs to `H`. Compute with integers

```
G = 4080 L K + 250 n₀ L C.
```

All 34 coordinate-fiber sums of every row of `LK` vanish. The symmetric matrix `G` has strictly positive diagonal-dominance margin in each row. Its smallest margin is 94,400,304,279,572,963,728,640, more than `249 · 4080 n₀ L`. Thus `G` is positive definite. On the orthogonal complement of `H` its quadratic form equals that of `4080 L K`. Together with `K H=0` this proves positive semidefiniteness of `K`.

Run `python3 research/Erdos835/Johnson/check_pair_moments.py` from the repository root to verify the integer certificate with Python's standard library. The full matrix check uses exact integer arithmetic in Python. The two parity statements in `PairParity.lean` were checked separately using Lean 4.33.1 on one CPU with one worker and a 4 GiB address-space limit. The kernel reported only `propext`, `Classical.choice` and `Quot.sound` for `reverse_cell_even`; `uniform_pair_obstruction` uses just `propext` and `Quot.sound`.

The general Johnson intersection numbers used in the walk identity are classical. See [McGinnis, *Combinatorial and Spectral Properties of Graphs and Association Schemes*, Theorem 2.2.2](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2018/04/MattMcGinnisFinal-25fo768.pdf).

A realization by actual blocks, counts at the intervening distances, and higher moments are outside this feasibility certificate.
