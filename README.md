# Sharp prime comparisons for k-primitive sets

For every integer $k\ge 2$, the critical exponent is $1/k$. This holds both when the other factors must be distinct and when a factor can be used repeatedly. [Read the five formal statements](Challenge.lean) or [see the proofs](Solution.lean).

## What the threshold means

Take a set $A$ of integers greater than one. In a $k$-primitive set, no member divides a product of at most $k$ distinct other members. The strong condition also forbids products with repetitions. For example, $\{4,5,6\}$ is 2-primitive but fails the strong condition because $4$ divides $6\cdot6$.

Fix a real exponent $s$. For which $s$ does the inequality

$$\sum_{n\in A,\ n\le x} w(n) \le \sum_{p\le x,\ p\text{ prime}} w(p)$$

hold for every admissible set and every real $x\ge2$? The set $A$ may be infinite. Each sum uses only the terms up to $x$.

* For $w(n)=n^{-s}$, the answer is exactly $s\ge1/k$. Both infima equal $1/k$, and both are attained.
* For $w(n)=n^{-s}/(\log n+h)$, each fixed real $h\ge0$ gives the same answer. When $k=1$, we also prove failure for every $s<1$ and $h\ge0$.
* For the power weight at $s=1/k$, any finite $k$-primitive set has total weight at most that of the distinct primes dividing its members. Equality holds exactly when every member is prime. The empty set qualifies.

[Chan, Lichtman and Pomerance](https://doi.org/10.1007/s00493-021-4695-2) asked for the exact exponent at $k=2$ and for improved bounds in general. Their lower bound for both versions was $1/k$. The support inequality gives the matching upper bound without limiting the number of prime factors. [Badalov](https://doi.org/10.6084/m9.figshare.35188549) treated the support inequality for $k=2$ with at most four prime factors counted with multiplicity. The least common multiple question is separate.

## How to check the result

Run `lake exe cache get`, then `lake build`. The five deliberate proof holes in `Challenge.lean` specify the comparison targets. The separate `Solution.lean` imports the proofs from `Products/`. [Comparator](comparator.json) checks the five declarations in the namespace `PrimeComparison`.

| Declaration | Source in the paper | Lean development |
| --- | --- | --- |
| endpoint | Theorem 3.1 | [Inequality](Products/KFinal.lean) and [equality](Products/KEqual.lean) |
| power_threshold, infima | Corollary 3.2 | [Power comparison and sharpness](Products/KLower.lean) |
| shifted_threshold | Theorem 1.1 for $k\ge2$ | [Upper bound](Products/ShiftedBase.lean) and [converse](Products/ShiftedLower.lean) |
| below_one | Theorem 1.1 for $k=1$, $s<1$ | [Counterexample](Products/ShiftedLower.lean) |

The proof groups prime factors, removes one witness at a time, and controls the remaining divisors on each prime support. A separate estimate handles $k=2$. To show sharpness, both the paper and Lean construct products from pairs of indices. The paper takes primes in a dyadic interval. Lean uses Chebyshev bounds and an intermediate exponent on a tail.

This branch ports the [product proofs](https://github.com/yankaled/primitive-sets/tree/8a5164cfd580062faacb32768fab97a76ac2175d/lean/products) to Lean 4.37.1. The [full paper and proof guide](https://github.com/yankaled/primitive-sets/blob/8a5164cfd580062faacb32768fab97a76ac2175d/VERIFICATION.md) cover further ordinary primitive-set results for $s\ge1$ outside this comparison.

## Acknowledgment and citation

This work was developed with assistance from OpenAI Codex. The system helped develop the mathematical arguments, draft the manuscript, write the Lean proofs, implement the numerical checks and review the results.

Yan Kaled. [*Extremal sums over primitive and k-primitive sets*](https://github.com/yankaled/primitive-sets/blob/v1.0.0/primitive-sets.pdf). Research manuscript, [v1.0.0](https://github.com/yankaled/primitive-sets/tree/v1.0.0), 30 December 2026.

The files in this branch are licensed under [CC BY 4.0](LICENSE). [Report an issue](https://github.com/yankaled/primitive-sets/issues).
