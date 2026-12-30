# An elementary prime estimate for Lemma 8.2

The proof in Lean uses a direct bound for the logarithmically weighted
sum over primes. Put
$$
 P(n)=\sum_{11\le p<n}\frac{\log p}{p},
 \qquad D(x)=\sum_{d\le x}\frac{\Lambda(d)}{d}.
$$
Here $\Lambda$ is the von Mangoldt function. We prove that for every
prime $p\ge318$,
$$
 \log p\le P(p)+2.728,\qquad P(p+1)+2.24\le\log p .
$$
The kernel checks these inequalities directly below $20000$.
For larger primes we use two finite combinations of log-factorials.

For real $z\ge0$ put $F(z)=\sum_{i=1}^N w_i\lfloor iz\rfloor$.
The two rational coefficient vectors in `FiveDualRows.lean`
are given by the positive and negative lists in namespaces
`L` and `U`, divided by $10^8$.
Each satisfies $\sum i w_i=N$. Set $V=\sum|w_i|$ and
$J=N^{-1}\sum i w_i\log i-\log N$. Their other properties are
$$
\begin{array}{c|c|c|c|c}
  &N&V&J& F(z)\quad (Nz\ge1) \\ \hline
 L&180&\le12.6&\ge0.3503&\le Nz\\
 U&30&\le6.5&\le0.5955&\ge Nz-\mathbf{1}_{z\ge1}.
\end{array}
$$
The checks on $F$ use only integer arithmetic.
Since $F(z+1)=F(z)+N$, take $0\le z<1$. For row $L$ we check $F(j/k)\le Nj/k$
for $0\le j\le k\le N$, $k\ge1$. This suffices by taking the largest
$j/k$ in this range at or below $z$. For row $U$ we
check $F((j/k)^-)\ge Nj/k$ for $k<Nj$ in the same range.
Use the smallest such fraction strictly above $z$ when $Nz\ge1$. If $Nz<1$ then $F(z)=0$,
which suffices on translating by any positive integer.
All logarithm bounds in these finite checks use
$2^a\le n^{16384}<2^{a+1}$ and
$0.693147\le\log 2\le0.693148$.

For integers $x\ge20000$ write
$$
 H(x)=\sum_{i=1}^N w_i\log(\lfloor ix/N\rfloor!)
     =\sum_{d\le x}\Lambda(d)F\bigl(x/(Nd)\bigr).
$$
The equality follows from $\log n=\sum_{d\mid n}\Lambda(d)$.
Thus $H_L(x)\le xD(x)$ and
$xD(x)\le H_U(x)+\psi(x/30)$, where
$\psi(y)=\sum_{d\le y}\Lambda(d)\le(4+\log4)y\le5.4y$.
The latter estimate is `Chebyshev.psi_le_const_mul_self`
in Mathlib. For $1\le y\le x$, comparison with the integral of
$\log t$ gives
$$
 |\log(\lfloor y\rfloor!)-(y\log y-y)|\le 1+\log x .
$$
Consequently $|H(x)/x-(\log x-1+J)|\le0.00055V$, using
$(1+\log x)/x\le0.00055$. Substitution yields
$$
 \log x-0.65663\le D(x)\le\log x-0.2209 .
$$

Higher prime powers contribute between $0.71$ and $0.757$ to $D(x)$.
For the lower bound keep powers $p^j$ for primes $2,3,5,7,11,13,17,19$
with $2\le j\le t_p$, taking $t_p=11,9,6,5,4,3,3,3$ respectively.
Each retained power is at most $20000$. For the upper bound sum the
geometric series $\log p/(p(p-1))$ over primes. The subtotal below
$20000$ is at most $0.756$. The remaining terms sum to at most $0.001$,
since for $u\ge2$ and $G(u)=(\log u+2)/u$,
$$
 \frac{\log u}{u(u-1)}\le G(u-1)-G(u),\qquad G(19999)\le0.001 .
$$
Now $1.3125\le\sum_{p<11}(\log p)/p\le1.3128$ and
$(\log x)/x\le0.0005$. Subtracting these contributions proves
the two bounds above.

We explain how this estimate supplies both inputs for
Lemma 8.2. With $\delta_p$ as in that lemma, every prime $p\ge11$ satisfies
$$
 \begin{aligned}
 \log p &\le P(p)+2.728\le(1+\delta_p)\log p,\\
 0.896\log p&\le P(p)+2.149\le P(p+1)+2.149\le\log p .
 \end{aligned}
$$
These follow from the two bounds above for $p\ge318$,
and from a direct check otherwise. Subtracting the corresponding terms
at $m$ proves the bounds for $S(v)$ in the paper on the two sides of every jump,
which suffices by monotonicity between jumps.

For the repeated-prime estimate take $K=2.32$ and put $T=\log317$.
Since $T\le P(318)+2.56$, the mass $s=P(p+1)-P(318)$ just after
a prime $p>317$ satisfies $s-0.32\le\log p-T$. Define
$Q(s)=e^{-(s-0.32)_+}+(0.32-s)_+$. If $u$ is the mass just before
this jump then $(s-u)317/p\le Q(u)-Q(s)$ by convexity of the exponential.
The total contribution beyond $317$ to the repeated-prime sum is therefore
at most $K Q(0)/(317-K)=1.32K/(317-K)\le0.0098$.
The finite subtotal through $317$ plus $0.0098$ is at most
$0.105\log11$, as required. Finally, for consecutive primes $r<m$
with $m>317$, we have $r\ge317$ and $P(m)=P(r+1)$, whence
$\log m-\log r\le2.728-2.149<\log 2$.
