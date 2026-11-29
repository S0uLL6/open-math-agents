# Lifting face colors through a common edge

For a fixed map of face colors, the remaining coloring problem has an exact bipartiteness test. At the first prime parameter, the two cliques through an edge can each pass this test while their union fails. The example below assigns colors to actual faces of the Johnson graph, including all faces of the complementary blocks.

## A test using only face colors

Let `m=k−1`, let the ground set have size `2m`, and let `d` color the rank-`m−1` faces with `k+1` labels. For a middle block `A` define

```
U(A) = all labels except { d(A\{x}) : x∈A }.
```

For `k≥3` and odd `k+1`, every witness to the registered restriction satisfies `U(A)={c(A),c(Aᶜ)}`. The known properness of the face coloring gives distinct labels on the `m` faces of `A`; the two colors of the complementary blocks are distinct and both absent. This is `vacancies_eq_pair` in Lean.

Create one graph vertex for each flag `(A,λ)` with `λ∈U(A)`. Join the two flags of a block. Between distinct blocks join flags with equal labels whenever their blocks are adjacent or are complements. The precise condition is

> A coloring `c` lifting the given `d` exists if and only if all lists have size two, `U(A)=U(Aᶜ)` for every middle block, and the flag graph is bipartite.

For necessity, assign a flag side according to whether its label is the direct color. If two adjacent blocks share a listed label, its side changes, since both the direct colors and the complementary colors are proper. Complementary blocks also exchange sides. Conversely, choose the label on the true side at each block. The internal edge makes the choice unique, the antipodal edges force complementary blocks to choose different labels, and adjacency edges enforce properness. Membership in the lists gives both missing-color conditions on every face.

`witness_iff_flag_coloring` verifies this equivalence for each fixed `d`, and `registered_iff_flag_obstruction` applies it to the precise H2 declaration. Given the lists, breadth-first search recovers a coloring or detects an odd cycle. The same test applies to an induced set of middle blocks closed under complementation, provided the local lists have size two and agree at antipodes.

## A seven-cycle on two triangles

Let `A,B` be the endpoints of an edge and `X,Y` two common neighbors. Suppose distinct labels `u,v,z` occur on these lists:

| Block | Required labels |
| --- | --- |
| A | u |
| B | v, z |
| X | u, v |
| Y | u, z |

The following seven flags form an odd cycle.

```
(A,u), (X,u), (X,v), (B,v), (B,z), (Y,z), (Y,u), (A,u).
```

Consequently, when the lists of `A,B` are disjoint, the distinct lists of common neighbors that use one label from each endpoint form a matching between the two endpoint lists. Two different cross pairs cannot share an endpoint label. The Lean proof `no_crossed_diamond` also applies to nonadjacent centers with two common neighbors.

There is an exact test for gluing the two clique orientations in a common case. Regard each block of a clique as an edge between its two listed labels. If each represented label occurs twice, this multigraph is a disjoint union of cycles, including parallel-edge cycles. Choosing the direct color orients an edge toward that label. The direct and complementary colors are both proper exactly when every cycle is oriented cyclically. Each cycle admits two choices. The two cliques through a Johnson edge share exactly the endpoint blocks, and their remaining blocks are pairwise nonadjacent across the cliques. Orientations therefore glue exactly when their choices agree at both shared blocks. If the two blocks belong to different cycles in either clique, that clique can accommodate both choices. If they lie on one cycle in each clique, both cycles must impose the same relative orientation at the shared blocks.

## A face coloring on all common neighbors at k=16

On the ground set `{0,…,29}`, put `S={0,…,13}`, `A=S∪{14}`, `B=S∪{15}`, and `H=A∪B`. The 16 extensions of `S` form the star clique. The 16 one-point deletions of `H` form the top clique. Together they contain both endpoints and all 28 common neighbors. Adjoin the complementary blocks to obtain 60 blocks.

`edge_face_colors.txt` assigns one of 17 colors to each of the 632 distinct 14-faces of those 60 blocks. Its entries follow increasing integer bit mask, with point zero as the least significant bit. Every one of the 9,632 adjacent pairs of faces has different colors. Computing vacancies from this one face map gives two-element lists that agree on all complementary blocks.

The following assignments give valid direct/complementary colors on each clique and its complement separately. Both cliques put `A,B` first. The star then lists `S∪{16},…,S∪{29}`. The top then lists `H\{0},…,H\{13}`.

| Clique | A | B | Third block | Fourth block | Remaining 12 blocks |
| --- | --- | --- | --- | --- | --- |
| Star | (0,1) | (2,3) | (1,2) | (3,0) | (4,5), (5,6), …, (14,15), (15,4) |
| Top | (0,1) | (3,2) | (1,3) | (2,0) | (4,5), (5,6), …, (14,15), (15,4) |

The third blocks `X=S∪{16}` and `Y=H\{0}`, together with the two shared blocks, give the displayed seven-cycle with `(u,v,z)=(1,2,3)`. Thus the common-edge test excludes these locally proper face data even though the two full cliques lift separately.

Run `python3 research/Erdos835/Johnson/check_edge_flags.py` from the repository root. This independently checks the face colors, the exact common neighborhood, both explicit separate lifts, all flags of the combined domain and the seven-cycle, using only Python's standard library. CaDiCaL found the face data. The verifier reads the explicit assignment and uses no solver. All four theorems in `EdgeFlags.lean` were checked with Lean 4.33.1 on CPU 8, one worker and a hard 4 GiB address-space bound. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

The certificate excludes this particular partial assignment. H2 requires an obstruction for every possible global face map for every prime in its range. The parent reduction establishes the two-point formulation and the properness of missing colors used here. See [the upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/37221) and [the original problem](https://www.erdosproblems.com/835).
