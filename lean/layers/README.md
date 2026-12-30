# Whole layers and crossings

See the [paper](../../primitive-sets.pdf) and [proof guide](../../VERIFICATION.md). The tables use the numbering of the combined paper. Identifiers in the source and the original record retain their earlier numbering.

## What the theorems say

For a primitive set $A$ of integers at least two, no two distinct members divide one another. Its mass is

$$W_{s,h}(A)=\sum_{n\in A}\frac{n^{-s}}{h+\log n}.$$

Rank counts prime factors with multiplicity. For example, $12=2^2\cdot3$ and $27=3^3$ both have rank three. The layer $\mathcal L_j$ contains all positive integers of rank $j$. See the [definitions](Layers.lean#L426).

| Result | Lean declaration | Conclusion |
|---|---|---|
| Theorem 1.2 | [`Whole.Verified.theorem_one`](Verified.lean#L26) | A maximizing layer exists. Every maximizing set is an entire winning layer, including at ties. The search ends at the first $j\ge1$ with $P_{j+1}(s)\le P_j(s)$, where $P_j$ is the sum of $n^{-s}$ on layer $j$. |
| Lemma 8.2 | [`Whole.Five.lemma5_unconditional`](LemmaFive.lean#L305) | For every prime cutoff $m\ge11$, the two specified shifts give the opposite strict inequalities for every adjacent pair of ranks, starting at zero. Their distance is less than the log of the preceding prime. |
| Lemma 8.3 | [`Whole.Verified.lemma_six`](Verified.lean#L15) | For $m=3,5,7$ and every $\ell\ge0$, a single pair of shifts works simultaneously for every $k\ge\ell+2$. |
| Theorem 10.1 | [`Whole.Checked.theorem_eight`](EndpointResult.lean#L10) | The least crossing exists near exponent one. All composite layers tying the primes have rank $R_T+O(1)$. The threshold displacement has the stated positive, continuous, nonconstant period-one factor. |
| Theorem 6.1 | [Whole.Verified.theorem_two](TheoremTwo.lean#L12) | A maximizer exists in any positive rank band, also under a prime restriction. Every winner fills a layer. |
| Corollary 9.1 | [Whole.Verified.corollary_seven](Crossing.lean#L94) | Crossings, the least crossing and all the winners there. |
| Theorem 1.1, $k=1$, $s>1$ | [Whole.Verified.ordinary_cutoff](Ordinary.lean#L106) | Exact cutoff criterion for every nonnegative shift, stated using the pure masses of ranks one and two. |

Read [`Main`](Layers.lean#L4003) for the exact existence and equality clauses. [`first_cut`](Layers.lean#L3984) identifies $J(s)$. The proof of [`winners`](Verified.lean#L31) exposes the equivalence for a given set. Several earlier declarations accept hypotheses for use in intermediate steps. In particular, `Whole.theorem_one` and `Whole.Checked.theorem_one` have extra arguments. Use `Whole.Verified.theorem_one` for the final result.

### How the classification and the endpoint fit together

[The crossing set](Endpoint.lean#L763) uses exactly the ranks from Corollary 9.1 with $2\le j\le J(s)$ and $P_j(s)>P_1(s)$. Its infimum is $H(s)$. Lean proves that this infimum is attained for all sufficiently small positive $\epsilon=s-1$. Thus the assertion about tied ranks has actual instances.

With $T=\log(1/\epsilon)$, the theorem includes the unique root $y>1$ of $y-1=\log(2y)$, the [definitions of $R_T$ and $B_T$](Endpoint.lean#L168), the prime series for $d_*$ and the product for $D(1/y)$. It proves

$$H(1+\epsilon)-h_* = \frac{B_T}{d_*}\big(\Phi(R_T)+o(1)\big),\qquad
\Phi(v)=\min_{k\in\mathbb Z}\{A\,2^{v-k}+C\,y^{k-v}\}.$$

The [constants](Endpoint.lean#L1751) use $P_o=G(2,0)$ for the cutoff 3. The error is a function tending to zero from the right. [`endpoint_winners`](Verified.lean#L41) combines the two theorems. At $H(1+\epsilon)$ the primes and at least one composite layer maximize the sum over **all** primitive sets. Every other maximizer is a whole layer in the same bounded rank window.

## How to inspect the certificate

[Classification record](verification.txt) · [Band and cutoff record](extension.txt) · [Independent numerical checks](checks.txt) · [Source checksums](SHA256SUMS)

Start at [Verified.lean](Verified.lean#L9). Its first theorem supplies all the finite estimates in `Whole.Grid.Elementary`. It combines the general proof in [KClose.lean](KClose.lean#L49) with the interval coverage proved in [KCertificate.lean](KCertificate.lean). For the final dependency checks, see [DependencyReport.lean](DependencyReport.lean). [Audit.lean](Audit.lean) covers the earlier analytic and structural lemmas.

Each proposed number is input to a proof. Lean's kernel reduces the integer operations with `decide +kernel`. If the enclosures fail, the proof term fails to type-check. No external program, stored log or compiled Boolean enters as an axiom. The report checks for dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

### From the infinite sums to integers

1. [Coefficient bounds](Expansion.lean#L1895) and [constant ranges](Constants.lean#L203) control high ranks. The error bound is $10^{13}(5/14)^j$.
2. [Quadrature](Quadrature.lean#L583) bounds the error in replacing each smaller-rank sum by a finite sum at $t_i=\exp(i/14)$ for $-5880\le i\le84$. [Möbius inversion](LogZeta.lean#L274), the [rank recurrence](GridEvaluation.lean#L39) and the [Euler transform](Eta.lean#L145) reduce the calculation to elementary functions.
3. The fixed-point arithmetic uses scale $2^{896}$. [KExpProof.lean](KExpProof.lean), [KZetaProof.lean](KZetaProof.lean) and [KRankProof.lean](KRankProof.lean) prove that the directed rounding encloses the required real quantities. The logarithm intervals include an offset of one so the calculation can use natural numbers even when a lower bound is negative.
4. The grid contains 5,965 nodes. The certificate numbers them from 0 to 5,964, so node $n$ is $t=\exp((n-5880)/14)$. For nodes 0 through 4,200, only the first power coefficient needs a linear shift in the comparison bounds. [KPrefixShift.lean](KPrefixShift.lean) turns that shift into a convolution. [KMomCert.lean](KMomCert.lean) certifies 129 weighted moments, and [KPrefixProof.lean](KPrefixProof.lean) proves both bounds for this whole interval.
5. For each of the remaining 1,764 nodes, a [logarithm certificate](KLogCert.lean) covers all 224 frequencies. Each `KZPart` file checks 12 such nodes. The matching `KBPart` file checks four [blocks](KBlock.lean) of three nodes each. It reuses the same frequency bounds at all three prime cutoffs.
6. [KCover.lean](KCover.lean) requires each block to start where the preceding one ended. Every merge checks the sum separately at every row and rank. [KCoverProof.lean](KCoverProof.lean) bounds the total rounding error. [KHeadProof.lean](KHeadProof.lean) checks that the resulting 22 rows of 129 entries lie within $10^{-46}$ of the [listed centers](GridData.lean). The strict comparisons in [Quadrature.lean](Quadrature.lean#L617) then give the signs used in Lemma 8.3.

## Comparison with the manuscript

The proof bounds the rank by charging immediate divisors in proportion to their multiplicities. After classification it recovers the exact cutoff by strict descent. For the bounded ranges, [TheoremTwo.lean](TheoremTwo.lean) also proves existence with the specified prime restriction. [Ordinary.lean](Ordinary.lean) extends each truncation by unused larger primes and proves equivalence with the global comparison.

* **Lemma 8.1.** Lean uses the first pair violating the implication and a line between two tangent slopes. The text follows the implicit zero curve.
* **Lemma 8.2.** Lean proves an [elementary prime estimate](PRIME-ESTIMATE.md) by signed combinations of log-factorials and finite checks. The article uses an estimate of Rosser and Schoenfeld.
* **Lemma 8.3.** Both arguments use pole subtraction and a grid. Lean bounds the Taylor remainder directly and proves the grid error using Poisson summation and the gamma reflection identity.
* **Theorem 10.1.** The two costs, their balance and the minimization over integer ranks agree. Lean uses fixed samples and interpolation for the odd layers. For the cost of changing the exponent it separates the prime term and estimates the remaining nonnegative coefficients. [FarhiCrossing.lean](FarhiCrossing.lean) supplies the needed result at exponent one.

## Reproduce the results

Use Python 3.10 or newer, elan, Lake and Lean 4.29.0. The [manifest](lake-manifest.json) pins mathlib to `8a178386ffc0f5fef0b77738bb5449d50efeea95`. Run these commands in the unpacked folder.

```sh
lake exe cache get
python3 verify.py
```

The verifier checks the source hashes and compiles the entire project in a new temporary directory with warnings treated as errors. It reads the axiom reports and rejects missing declarations or unexpected axioms. The arithmetic is expensive. The default is two concurrent numerical batches. On a machine with limited memory use `python3 verify.py --jobs 1`. A complete run ends with `PASS complete kernel verification. Only standard axioms were found.`

To check the prefix, the node bounds and the exact sums with Lean's Init library alone, run `python3 verify.py --certificates-only`. The full run also checks all 2,838 comparisons with the published centers in `GridData.lean` and proves the bounds on the infinite sums.

Use `--env` with a local `LEAN_PATH` for prebuilt pinned dependencies. Use `--replay` to run a further `leanchecker` pass after compilation. This repeats the numerical checks. If you edit the sources, `--modified` skips the release checksum comparison.

For an independent check using only Python integer arithmetic, run `python3 integer_grid.py`. To repeat the other numerical checks, use a Python environment with the pinned version of python-flint.

```sh
python3 -m pip install -r requirements.txt
python3 large.py
python3 analytic_bounds.py
python3 certify.py
python3 grid_data.py
python3 grid_bounds.py
```
