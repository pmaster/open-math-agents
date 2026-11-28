# Sharp random universality for inflations by monotone intervals

Ever-Hadani's W39 already established simultaneous containment at the sharp coefficient for monotone inflations when each block has length at least a sufficiently large constant times the square root of log k. Our result allows arbitrary block sizes, including singletons, with a bound on the total number of blocks. [Earlier monotone-inflation theorem](https://github.com/adamhadani/superpatterns/blob/8a7c3a90362d9e25e0e43034aaa4df687ee5f736/experiments/w39-shared-squares/proof.md)

For every fixed $\varepsilon>0$ there is a constant $\delta>0$ such that one uniformly random permutation of length $N=\lceil(1+\varepsilon)k^2/4\rceil$ contains, with probability $1-\exp(-\Omega_\varepsilon(k))$, **every** length-$k$ permutation obtained by inflating at most $\delta k$ points by increasing or decreasing permutations. The base permutation, block sizes, and individual signs can all be chosen after seeing the host. An inflation block must be an interval of consecutive positions whose values also form an interval. In particular, this settles the conjectured upper bound for every prescribed sublinear bound on the number of blocks. The family contains the increasing permutation, so the asymptotic coefficient $1/4$ is sharp.

## A dense grid of usable squares

For each $\eta>0$ there is a $p_0(\eta)<1$ such that a square iid Bernoulli matrix of side $Q=\lceil(1+\eta)r\rceil$ and density $p\ge p_0(\eta)$ contains all permutation matrices of order $r$ as ordered patterns, with failure probability $\exp(-\Omega_\eta(r))$. An ordered copy uses distinct increasing lists of rows and columns and only requires the designated cells to be one.

This is an application of the shifted short-tuple argument of Chen and Wang. Choose $\gamma>0$ with $(1+\gamma)^2<1+\eta$ and $p_0$ with $(1+\gamma)p_0>1$. Let $b=\lceil C\log r\rceil$, $a=\lceil r/b\rceil$, $T=\lceil(1+\gamma)a\rceil$, and $\ell=\lceil(1+\gamma)b\rceil$. Use $T$ disjoint consecutive column strips of width $\ell$, which fit for large $r$. There are $s=Q-r+1$ row shifts $t=0,\ldots,s-1$. For each ordered tuple $w$ of at most $b$ distinct row labels in $[r]$, call the test at $(t,j)$ bad if the rows $w+t$, in the given order, cannot be found in increasing columns of strip $j$.

A greedy search reads one fresh Bernoulli cell per column. Its failure probability is at most $\Pr(\operatorname{Bin}(\ell,p)<b)\le e^{-c b}$, with $c>0$ depending only on $\eta,p_0$. For fixed $w$, the $sT$ tests form a read-$b$ family of functions of independent cells. A given cell can be used by at most one shift per label, and belongs to only one strip. Write $B_w$ for the set of bad tests. Choose $0<\theta<\gamma$. The read-$b$ Chernoff bound, using $D(q\Vert p')\ge q(\log(q/p')-1)$ at $q=\theta/T$, gives

$$
\Pr(|B_w|\ge\theta s)
\le \exp\left\{-\frac{\theta s}{b}
       \big(cb-\log(T/\theta)-1\big)\right\}
\le e^{-\theta cs/2}
$$

for sufficiently large $C=C(\eta)$. A union bound over at most $b r^b$ tuples leaves failure probability exponential in $r$. On the resulting event, cut any permutation into $a$ consecutive tuples. At each shift process strips in order, retrying the current tuple after a failed test. If all shifts fail, each has at least $T-a+1>\gamma a$ failures. But all the failures are among the $a$ tuples' bad tests and number fewer than $\theta sa$, a contradiction. This proves the dense-grid assertion. It embeds all smaller orders as well, by padding a target to order $r$. [Chen and Wang, §§3–4.1](https://arxiv.org/html/2610.13530v2)

## Lifting the grid embeddings

Choose $\eta>0$ so that $(1+\eta)^5<1+\varepsilon$. In a square containing a Poisson point process of expected size $(1+\eta)m^2/4$, the probability of containing both an increasing and a decreasing $m$-point subsequence tends to one as $m\to\infty$. Conditional on its point count, the square defines a uniform permutation. The Poisson law of large numbers and the limit $\operatorname{LIS}(\sigma_n)/\sqrt n\to2$ in probability give the result for either sign, and a union bound gives both. Fix a finite $m=m(\eta)$ large enough that this probability exceeds $p_0(\eta)$. [Logan and Shepp](https://doi.org/10.1016/0001-8708(77)90087-5) · [Baik, Deift and Johansson](https://arxiv.org/abs/math/9810105)

Set $\delta=\eta/m$, $r=\lceil(1+\eta)k/m\rceil$, and $Q=\lceil(1+\eta)r\rceil$. Divide the unit square into $Q^2$ congruent squares. Sample a homogeneous Poisson process with mean

$$
\mu=Q^2(1+\eta)m^2/4
=\left((1+\eta)^5+o(1)\right)k^2/4.
$$

Each square independently supports both monotone orientations of length $m$ with probability at least $p_0(\eta)$. Hence, with failure probability $\exp(-\Omega_\varepsilon(k))$, the grid of usable squares contains every base permutation of length at most $r$.

Given a target, round each of its block lengths up to a multiple of $m$. Padding increases the total length by at most $m\delta k=\eta k$. Subdividing the padded blocks into length-$m$ pieces gives at most $r$ pieces, each monotone and each occupying an interval of positions and an interval of values. Find the resulting base permutation in distinct rows and columns of the usable-square grid. Taking the required orientation in each chosen square embeds the padded target, which contains the original one.

Finally, use a single infinite iid sequence of uniform planar points. Its first $K$ points with $K\sim\operatorname{Poisson}(\mu)$ have exactly the process law above, and its first $N$ points induce a uniform length-$N$ permutation. Since $\mu<N$ by a fixed factor for large $k$, $\Pr(K>N)=\exp(-\Omega_\varepsilon(k^2))$. Pattern containment increases under addition of points. This proves the fixed-length probability bound.

The argument combines the published short-tuple lemma with the classical increasing-subsequence limit. It gives no upper bound at coefficient $1/4$ for unrestricted patterns. Permutations with many short intervals, and permutations with no nontrivial intervals at all, remain outside the assertion. The sources checked do not state this simultaneous criterion for monotone inflations. [He and Kwan](https://mkwn.github.io/URP.pdf) · [Chen and Wang](https://arxiv.org/abs/2610.13530)
