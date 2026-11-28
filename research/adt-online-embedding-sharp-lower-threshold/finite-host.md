# The finite permutation host has the same online threshold

For a uniform permutation of $[N]$, reveal its exact ranks in order to an online algorithm. The algorithm may know $N$ and may use independent randomness. Let $\hat\beta(\pi)$ be the minimum $N$ for which such an algorithm embeds the prescribed $k$-pattern $\pi$ with probability at least one half. Altschuler, Dubroff and Tikhomirov proved $\hat\beta(\pi)\le(1+o(1))\beta(\pi)$, uniformly over targets. The reverse inequality also holds. In fact, for $\delta=k^{-1/4}$, every policy's success probability tends to zero uniformly over $\pi$ and over $N\le(1-\delta)\beta(\pi)$. Consequently $\hat\beta(\pi)=(1+o(1))\beta(\pi)$ uniformly. [Finite-host model and Proposition 1.15](https://arxiv.org/html/2608.19050v1#A1.SS1)

Use the padded interval potential, single-split estimate, and notation of [the iid proof](README.md). Identify rank $j$ with the point $(j-1/2)/N$ of the unit interval. If the algorithm makes an acceptance inconsistent with its earlier choices, it already fails. On such histories freeze its potential at the value before the invalid decision. On successful histories the potential follows the usual interval rule. The case $N<k$ is immediate, so assume $k\le N\le(1-\delta)\beta\le k^2$.

Before the next draw let $s$ be the number of remaining ranks and let $R_s$ be their set. Conditional on the prefix of the host the next observation is uniform in $R_s$, and unconditionally $R_s$ is a uniform $s$-subset. Put $\gamma=\delta/16$ and $A=20\log(N+1)/\gamma$. With probability at least $1-(N+1)^{-7}$ one has, simultaneously for every $s$ and every consecutive interval $J$ of grid ranks,
$$
 |R_s\cap J|\le (1+\gamma)s\,|J|/N+A. \tag{1}
$$
Indeed, the hypergeometric variable $X=|R_s\cap J|$ with $p=|J|/N$ satisfies $\mathbb E e^{tX}\le\exp(sp(e^t-1))$. This follows by expanding $(1+u)^X$ for $u=e^t-1$ and using $\mathbb E\binom Xj\le\binom{s}{j}p^j$, since specified draws all fall in $J$ with probability at most $p^j$. At $t=\gamma/2$, $e^t-1\le t(1+\gamma)$, so the exceptional probability for one $(s,J)$ is at most $e^{-tA}=(N+1)^{-10}$. Fewer than $(N+1)^3$ choices give (1).

Given the past, let $W(u)$ be the potential's positive decrease obtained by accepting the next legal rank at location $u$, and zero outside the legal interval. Then $W\le B=4(k+1)/\delta$, $\int_0^1 W\le1$, and the positive superlevel sets of $W$ are intervals. The latter follows from convexity of $a/x+b/(1-x)$ and truncation to one physical interval. Any real interval of length $\ell$ contains at most $N\ell+1$ grid points. Integrating (1) over the superlevel sets of $W$ therefore gives
$$
 \frac1s\sum_{u\in R_s}W(u)
 \le (1+\gamma)\bigl(1+B/N\bigr)+AB/s=:m_s .
$$
Kill the positive-decrease process by setting its current and all future increments to zero immediately before the first draw at which the current remaining set violates (1). The test is measurable from the past. The resulting increments $Y'_t\in[0,B]$ have conditional mean at most $m_s$ on every history. On the joint good event they agree with the original positive decreases.

The sum of the conditional mean bounds satisfies
$$
 D:=\sum_{s=1}^N m_s
 \le N(1+\gamma)+(1+\gamma)B+AB(1+\log N)
 \le (1-3\delta/4)\beta
$$
for all sufficiently large $k$, uniformly as claimed. In fact $AB(1+\log N)=O(k^{3/2}\log^2 k)=o(\delta\beta)$, since $\beta\ge k^2/4$. The initial potential $v=\beta/(1+\delta/2)$ exceeds $D$ by at least $\delta\beta/4$. Conditional convexity and iteration, as in the iid proof, bound
$$
 \Pr\left(\sum Y'_t\ge v\right)
 \le \exp\bigl((-tv+(e^t-1)D)/B\bigr)
 \le \exp(-\delta^2\beta/(64B))
$$
on taking $t=\delta/8$. Success implies that the sum is at least $v$ unless the discrepancy event fails. The total success probability is thus at most $(N+1)^{-7}+\exp(-k^{1/4}/2048)$, which tends to zero uniformly. The cited upper bound now gives the median-threshold equivalence.
