# Extremal sums over primitive and k-primitive sets

Yan Kaled · Independent Researcher

[Read the paper](primitive-sets.pdf) · [LaTeX source](primitive-sets.tex) · [Proof guide](VERIFICATION.md)

For which exponents and shifts do the primes maximize

$$\sum_{\substack{n\in A\\n\le x}} \frac{n^{-s}}{\log n+h}$$

for every cutoff $x\ge2$? Theorem 1.1 gives the answer for every positive integer $k$, with or without repetition in the forbidden products.

* For $k\ge2$ the exact threshold is $s=1/k$ at every shift $h\ge0$. Theorem 3.1 proves the stronger finite inequality on the supporting primes. Corollary 3.2 includes the pure power problem.
* For ordinary primitive sets at $s=1$ the supremum is the larger of one and the sum over the primes. Theorem 4.1 determines when it is attained and answers Farhi’s question. Sections 5 and 11–14 give the stability and sharp correction results.
* For $s>1$ every maximizing primitive set is an entire layer of integers with a specified number of prime factors, counted with multiplicity. Theorems 1.2 and 6.1 give the classification. Sections 9–10 determine the transition from the primes to higher layers and its behavior at both ends.

At $s=1.10$, the primes alone win at $h=18$ and the semiprimes alone win at $h=19$. Exactly these two sets tie at a shift between 18.37 and 18.38.

## Reproduce the work

From the root, with Python 3.10 or later, check the file hashes, recorded Lean reports and selected arithmetic. This command works offline.

```sh
python3 -B verify.py
```

To regenerate the paper with pdfLaTeX and latexmk, use a separate output directory.

```sh
latexmk -pdf -halt-on-error -outdir=build primitive-sets.tex
```

The [proof guide](VERIFICATION.md) lists the statements proved in Lean, the differences in argument and the steps proved in prose. It includes full rebuild instructions and the independent numerical checks. The three Lean projects retain their own dependencies and belong to this paper.

## Earlier versions

This paper incorporates the arguments of [Sharp Erdős sums on primitive sets](https://github.com/yankaled/farhi-primitive-sets/tree/3c72cd72ff24400f63e89798d350d355384eeeb2) and [The critical exponents of k-primitive sets](https://github.com/yankaled/k-primitive-sets/tree/25d2348cda0dbd11cb73d9165cd35f3356ff9afa). Both are cited in the bibliography.

## License

The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the manuscript, including its LaTeX source and PDF. The Lean and Python files are outside that license.

## Acknowledgment and citation

This work was developed with assistance from OpenAI Codex. The system helped develop the mathematical arguments, draft the manuscript, write the Lean proofs, implement the numerical checks and review the results.

Yan Kaled. [*Extremal sums over primitive and k-primitive sets*](https://github.com/yankaled/primitive-sets/blob/v1.0.0/primitive-sets.pdf). Research manuscript, [v1.0.0](https://github.com/yankaled/primitive-sets/tree/v1.0.0), 30 December 2026.
