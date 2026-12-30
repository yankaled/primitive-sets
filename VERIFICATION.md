# How to check the proofs

The [paper](primitive-sets.pdf) uses a common cutoff comparison to solve the product, translated and shifted problems. Lean checks the individual results listed below. Theorem 1.1 brings them together in the text. No single Lean declaration states every clause of that theorem.

## The classification on page 1

| Range | Lean statement | What is checked |
|---|---|---|
| $k\ge2$, all real $s$ and all $h\ge0$ | [`KPrim.shifted_ordinary_iff` and `KPrim.shifted_strong_iff`](lean/products/ShiftedLower.lean) | The cutoff comparison for every allowed set and every real cutoff $x\ge2$ is equivalent to $s\ge1/k$. The two predicates allow distinct factors and repeated factors, respectively. |
| $k=1,\ s<1$ | [`KPrim.shifted_one_fails`](lean/products/ShiftedLower.lean) | For every nonnegative shift a strong counterexample exists. With one factor the two definitions coincide. |
| $k=1,\ s=1$ | [`Farhi.Paper.ViaLayers.theorem1`](lean/translated/LayerLimits.lean) | The supremum, the unique maximizer through the crossing and nonattainment above it. Section 2 of the paper converts this full-sum statement to the cutoff criterion. |
| $k=1,\ s>1$ | [`Whole.Verified.ordinary_cutoff_iff` and `ordinary_cutoff`](lean/layers/Ordinary.lean) | Equivalence with global optimality of the primes. The allowable shifts are all nonnegative shifts if $P_2(s)\le P_1(s)$, and otherwise end at the attained least crossing. Section 6 identifies the exponent separating these cases. |

The proof for the shifted product case transfers the endpoint inequality to the new weight. For the converse both proofs construct sets of products from pairs of integer indices. The text chooses primes in $[N,2N]$. Lean uses Chebyshev’s bound on the supply of primes and transfers the proposed bound to an intermediate exponent on a tail. See the [product proof notes](lean/products/README.md).

## Theorem guide

Names in Lean retain the numbering of the separate developments. The left column uses the numbers and pages in this manuscript.

| Result | Main declaration or file |
|---|---|
| Theorem 1.2, p. 2. Whole layers and all equality cases | [`Whole.Verified.theorem_one` and `winners`](lean/layers/Verified.lean) |
| Theorem 3.1 and Corollary 3.2, p. 3. Prime support, endpoint equality and critical exponents | [`KPrim.Paper.theorem1` and `corollary2`](lean/products/PaperAudit.lean) |
| Theorem 4.1 and Proposition 4.2, pp. 8–9. Translated sum and random chain | [`Farhi.Paper.ViaLayers.theorem1`](lean/translated/LayerLimits.lean), [`Farhi.Jumps.proposition4`](lean/translated/UniformJumps.lean) |
| Theorem 5.1 and Corollary 5.2, pp. 11–13. Sharp stability and limits | [`Farhi.Jumps.Stable.theorem7` and `corollary8`](lean/translated/StabilityArgument.lean) |
| Theorem 6.1, p. 13. Bounded ranks with a prime restriction | [`Whole.Verified.theorem_two` and `ordinary_band`](lean/layers/TheoremTwo.lean) |
| Lemmas 8.2 and 8.3, pp. 18–20. Uniform estimates | [`Whole.Five.lemma5_unconditional`](lean/layers/LemmaFive.lean), [`Whole.Verified.lemma_six`](lean/layers/Verified.lean) |
| Corollary 9.1, p. 23. Crossings, the least shift and tied layers | [`Whole.Verified.corollary_seven`](lean/layers/Crossing.lean) |
| Theorem 10.1, p. 26. Tying ranks and periodic leading factor | [`Whole.Checked.theorem_eight`](lean/layers/EndpointResult.lean), [`Whole.Verified.endpoint_winners`](lean/layers/Verified.lean) |
| Theorem 11.1 and Corollary 11.2, p. 28. Best correction and tail supremum | [`Farhi.Paper.Direct.theorem2` and `weighted_corollary`](lean/translated/DirectProof.lean), [`Farhi.exact_tail`](lean/translated/Farhi/Cutoff.lean) |
| Theorem 13.2, p. 36. Individual layer expansions | [`Farhi.Paper.Final.theorem14`](lean/translated/LayerAsymptotics.lean) |
| Theorem 14.1, p. 38. Strict next-order threshold | [`Farhi.Paper.Direct.theorem15`](lean/translated/DirectProof.lean) |

### Where the arguments differ

The [chain dependency report](lean/translated/exact/routes.log) traces the construction from independent uniforms through the translated supremum theorem. It checks which lemmas the final result uses. The alternative estimate `Farhi.AppendixB.from_citation` assumes the cited bound. The main proof uses `Farhi.crossing_enclosed`, proved independently. See the [translated-sum notes](lean/translated/README.md).

The [layer notes](lean/layers/README.md) give details of the transport argument, the elementary substitute for the prime estimate and the proof of the periodic asymptotic. For the grid, Lean checks integer intervals by kernel reduction. The 5,965 nodes give 2,838 comparisons across 22 shifts and 129 ranks. The [independent numerical checks](lean/layers/checks.txt) use a different implementation.

### What to review in the text

* Section 2 and the conclusion in Section 9 assemble the cases, including the cutoff step at $s=1$ and strict equality for finite truncations. Theorem 3.1 has its own formal endpoint equality result.
* Sections 6 and 9 identify the pure sum thresholds, prove continuity and strict increase of the curve, and derive the finite graph algorithm, quantitative bounds and Proposition 9.2 at the upper endpoint.
* Appendix D provides the numerical brackets. [ranks.py](checks/ranks.py) checks signs at rational exponents. [examples.py](checks/examples.py) encloses the four sample crossings. The reductions and error estimates are in the text.

## Reproduction

From the root, run `python3 -B verify.py` with Python 3.10 or later. It checks the manifests, the archived axiom and source records, the cutoff table extracted from the TeX and a selection of arithmetic tests. The saved reports allow only `propext`, `Classical.choice` and `Quot.sound`. This command reads the records without invoking Lean.

For the additional numerical checks install the pinned dependency in a Python environment and run

```sh
python3 -m pip install -r lean/layers/requirements.txt
python3 -B verify.py --grid
```

### Rebuild the proofs from source

Use elan, Git and Lake. The product proof uses Lean 4.34.1. The translated-sum and layer proofs use Lean 4.29.0. All three directories pin mathlib and share one manuscript. Run these commands at the repository root with sufficient space for the mathlib builds.

```sh
(cd lean/products && lake update && lake exe cache get)
(cd lean/translated && lake exe cache get)
(cd lean/layers && lake exe cache get)
python3 -B verify.py --rebuild
```

The rebuild compiles each project in a fresh temporary directory after reading the records. The product verifier also replays all its modules. The layer grid can take substantial time. To repeat kernel replay for the layer proofs as a separate check, run `python3 -B verify.py --replay --jobs 1` from `lean/layers`.

### Verification records

* [Products](lean/products/verification.txt) includes the source hashes, statements, dependencies and kernel replay for 20 modules.
* [Translated sums](lean/translated/exact/statements.log) contains the statement audit. The project covers 166 Lean files. [Proof routes](lean/translated/exact/routes.log) records the chain and lower-bound dependencies.
* [Whole layers](lean/layers/verification.txt) records the staged verification for 419 modules. [Restricted ranks and cutoffs](lean/layers/extension.txt) adds 12 modules. The failed test in the first record deliberately changes one certificate entry to check that the kernel rejects it.
