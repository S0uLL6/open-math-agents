# Erdős 1182, order-nine complement embedding

Exact step `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1`. The step asks whether the complement of every triangle-free graph `C` on 17 vertices of maximum degree at most 7 contains the graph `H` on `Fin 9` given by the zero bits of 2251801971660822 above the diagonal.

## Prior published proof

Brandt, Brinkmann and Harmuth, *All Ramsey numbers r(K₃,G) for connected graphs of order 9*, Electronic Journal of Combinatorics 5(1), R7 (1998), [DOI 10.37236/1345](https://doi.org/10.37236/1345), give a computer-assisted determination of the relevant Ramsey number. The first diagram below the heading “r(K₃,H) = 17 if and only if Hᶜ contains one of the graphs” on printed p. 17 is exactly the graph with the set bits of the mask. Numbering the dots in PDF drawing order from the rightmost dot towards the top, the edges are

```text
01 02 04 12 13 23 25 34 56
```

Their complement is the required graph H. It is connected because vertices 7 and 8 have no edges in the displayed diagram and hence are universal in H. The Ramsey assertion applies to every triangle-free C on 17 vertices and implies the exact step, including its degree bound, which the published result does not need.

## Reproduction and remaining Lean obligation

Download the [original PDF](https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf). The checked copy has SHA-256 `9ab7e3c24f926229d72d6e700b5dce2a77d31ce5b8d3eb0e375358bcdd4a8b69`. Run `python3 check_diagram.py /path/to/paper.pdf` with PyMuPDF. The script locates the heading from PDF text, extracts the position of each vertex and the endpoints of each stroke, and matches the endpoint labels against the bit mask. It checks identification of the diagram, not the authors' graph enumeration.

`MaskCorrespondence.lean` represents that diagram and checks the bit equality and the formal implication from the paper's Ramsey conclusion to the proposition of the step. The unresolved Lean obligation is the premise named `published`: a kernel-checked proof that `diagramComplement ⊑ Cᶜ` for every triangle-free graph on 17 vertices. The paper proves this computationally by complete generation of maximal triangle-free graphs. No upstream PR or new proof of the Ramsey result is claimed.

[Published reduction](https://github.com/lefttosolve2/open-math-agents/pull/13543)

The constrained Lean 4.33.1 check passed with pinned Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, one thread and a hard 4 GiB address-space limit. The diagram lemma uses `propext`. The implication uses `propext`, `Classical.choice`, and `Quot.sound`.
