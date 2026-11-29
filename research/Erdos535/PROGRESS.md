# Erdős 535 — R2.H1 literature finding

The exact step is `Erdos535.erdos_535.variants.sunflower_strong.R2.H1`. It asks for one normalized restriction-monotone semiring homomorphism on four-party complex tensors for which the sum of the wire prices of pairs `01` and `23` is strictly larger than either alternative pair sum.

The result follows from Theorem 1.1(1–2) of OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, dated 24 November 2026. Theorem 1.2 and Section 2.2 give the same implication. Section 16 concludes the existence proof. The authors' README describes their Lean development as formalizing selected related results with hypotheses on a Euclidean chart. The existence theorem is a published preprint result. No checked Lean proof of this exact step was located.

- [Original PDF, pinned release](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
- [Readable PDF mirror](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
- [Authors' formalization scope](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)
- [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/16169)

## Specialization to the Lean statement

Take four sites in the real Euclidean plane with labels 0, 1, 2, 3 at (0,0), (1,1), (0,1), (1,0), respectively. Use complex coefficients in the theorem. On their set S, the theorem supplies a single spectral point F_S and a positive price multiplier c such that the scaled log-price of a binary wire is its Euclidean length. In this square c = W(S) = 2 by the half-perimeter formula, though positivity suffices.

The paper takes restrictions by independent local linear maps, direct sums at all parties, and grouped tensor products. Its spectral point fixes 0 and 1 and preserves both semiring operations. Restriction monotonicity makes it constant on mutual restriction classes, so it descends to the reduction’s `TensorClass` and gives a member of `normalizedSpectrum`. For a pair of distinct sites i,j, `Raw.maskDiagonal ℂ {i,j} (Fin 2)` is the binary wire in Section 2.2. The support comprises the two assignments with equal endpoint labels. Each remaining party has a one-dimensional factor. Thus the reduction's `maskDiagonalPrice φ 1 {i,j}` equals the Euclidean length divided by c.

Both diagonal wires have length √2, and all four side wires have length 1. The left side of the strict inequality, a maximum of the two side-pair sums, equals 2/c. The right side equals 2√2/c, which is larger since c > 0. This establishes the exact existential statement on paper.

The parent arithmetic problem and the recently settled ordinary sunflower conjecture are separate statements. The source for this finding is the Euclidean spectral-point existence theorem. No PR or Lean result is claimed for this finding.
