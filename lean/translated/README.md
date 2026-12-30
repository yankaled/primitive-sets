# Translated Erdős sums on primitive sets

For a nonnegative shift $h$, the supremum over primitive sets of
$\sum_{n\in A}1/(n(\log n+h))$ is the larger of 1 and the sum over the primes.
The primes uniquely attain it up to and including the crossing. Above the crossing
no set attains the supremum.

Start with [`Farhi.Paper.Direct.manuscript`](DirectProof.lean#L155).
It combines the supremum theorem, the sharp tail correction, the weighted
tail supremum, both layer expansions and the next threshold.
[Definitions](Paper/Claims.lean) specify the constants, error bounds and quantifiers.
Numbers in source comments, declaration names and saved reports refer to the
earlier numbering of these results.

| Result | Lean declaration |
|---|---|
| Random chain from independent uniforms | [`Farhi.Jumps.proposition4`](UniformJumps.lean#L1208) |
| Supremum and attainment | [`Farhi.Paper.ViaLayers.theorem1`](LayerLimits.lean#L113) |
| Sharp stability | [`Farhi.sharp_stability`](Farhi/Stability.lean#L70) |
| Ordinary tail bound | [`Farhi.exact_tail`](Farhi/Cutoff.lean#L81) |
| Sharp correction and weighted tails | [`Farhi.Paper.Direct.theorem2` and `weighted_corollary`](DirectProof.lean#L107) |
| Layer asymptotics | [`Farhi.Paper.Final.theorem14`](LayerAsymptotics.lean#L226) |
| Next threshold, including failure at equality | [`Farhi.Paper.Direct.theorem15`](DirectProof.lean#L138) |

The [dependency audit](exact/routes.log) traces the random chain into the
combined result. The alternate crossing estimate in `Farhi.AppendixB.from_citation`
takes the cited estimate as a hypothesis. The main proof uses the independent
[`Farhi.crossing_enclosed`](Farhi/Crossing.lean#L123).

## Verification

Run these commands in this directory with Lean 4.29.0, Lake, Git and Python 3.10
or newer. The manifest pins mathlib. The checker compiles all 166 Lean files in
dependency order, treats warnings as errors and checks the axiom reports.

```sh
lake exe cache get
lake env python3 check_draft.py --jobs 1
```

To inspect the [saved statements](exact/statements.log) and validate the saved
reports without compiling Lean, run `python3 -B check_draft.py --logs-only`.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
Use `shasum -a 256 -c SHA256SUMS` to check file integrity.
