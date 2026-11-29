# Maximum 155 with second element at most 150

The exact open ID is `Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H4.R1.H1.R1.H1`. A counterexample is a nine-element set of positive integers with maximum 155, second element at most 150 and 512 distinct subset sums. The larger variance, sum and upper-tail hypotheses in the registered statement may be dropped by this search.

The merged sibling proof for second element 151 supplies the certified rank bounds. After removing the chosen largest entries, the maximum of the remaining subset of cardinality 1 through 8 must be at least 2, 25, 44, 74, 100, 120, 134, 143 respectively. Choosing another element x requires that no signed subset-sum difference of the chosen entries equal x. The free-difference mask for the extended prefix intersects the old mask with its two shifts by x. These necessary conditions cover every sum-distinct set.

`enumerate.py` exhausts the eight possible second values. It returns zero nine-element completions for each, using Python arbitrary-precision integers. `Prefix.lean` gives the first independent kernel equality for second element 143 and third element 134. The corresponding callback is the signed-difference search used in the merged sibling proof, with the same rank bounds. The proof was checked on pinned Lean 4.33.1 using one worker, one CPU and a hard 4 GiB address-space limit. Its axiom audit reports only `propext`.

The remaining Lean obligations are the certificates for the other third elements when the second is 143 and all third elements for seconds 144 through 150, together with the link from the registered statement to the initial search state. The entire registered statement has a computational candidate proof. It has not yet passed the official audit.
