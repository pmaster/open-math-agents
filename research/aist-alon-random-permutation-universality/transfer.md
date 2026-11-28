# From fixed-size online embeddings to simultaneous random universality

Adam Ever-Hadani publicly offered a counterexample to the full sharp conjecture on November 10, before this release. His manuscript argues that the sequence of repeated descending pairs requires a coefficient strictly above 1/4. We have not independently verified that proof. The claimed obstruction is consistent with our upper bound. [Earlier counterexample manuscript](https://github.com/adamhadani/superpatterns/blob/8a7c3a90362d9e25e0e43034aaa4df687ee5f736/output/pdf/layered-refutation.pdf)

Let $\beta(\rho)$ be the minimum expected number of iid uniform marks needed by an online algorithm to embed a specified permutation $\rho$. Write $B_m=\max_{\rho\in S_m}\beta(\rho)$. Fix $m$. For every $C>B_m/m^2$, a uniform permutation on $\lceil C k^2\rceil$ letters contains **all** length-$k$ permutations with probability tending to one. Consequently this holds for every $C>0.50568$, by Theorem 1.5 of Altschuler, Dubroff and Tikhomirov. The lower obstruction from the longest increasing subsequence remains $1/4$. [Altschuler, Dubroff and Tikhomirov, Theorems 1.1 and 1.5](https://arxiv.org/html/2608.19050v1)

## The local rule

Give $m$ consecutive ranks a common band of height one. View Poisson points of area intensity one in the band as a rate-one stream with independent uniform vertical marks. The optimal online rule for a specified order $\rho$ takes the first mark in an acceptance interval and recursively repeats in the available subintervals for lower and upper ranks. The expected total horizontal waiting time is $\beta(\rho)$: the spacings of the Poisson clock have mean one and are independent of the marks. Let $\mu_{\rho,j}$ be the mean waiting time of its $j$-th request, so $\sum_j\mu_{\rho,j}=\beta(\rho)$.

For this fixed $m$, all the conditional acceptance widths in a unit band have a common positive lower bound $\lambda_m$. To see this, the optimal relative interval $[a,b]$ has $b-a>0$. If a nonempty lower subpattern remains, then $a>0$, since its positive cost contributes a divergent $\int_0^b dx/x$ at $a=0$. Likewise $b<1$ if an upper subpattern remains. There are finitely many patterns of sizes up to $m$, and at most $m$ nested choices. Thus every nonempty child interval retains a fixed positive fraction of its parent, and its relative acceptance width also has a finite positive minimum. The scaled waiting time at any step is consequently dominated by an exponential random variable of rate $\lambda_m$. Only the existence of this bound for fixed $m$ will matter. [Optimal acceptance rule](https://arxiv.org/html/2608.19050v1#S3)

## Planning a target

Pad $k$ up to the next multiple of $m$ and call the padded length $n$, so $n=k+O_m(1)$. It suffices to handle all permutations of length $n$. Put $q=n/m$, split the ranks into $q$ bands of $m$ ranks, and split the positions, in order, into $r=\lceil n/b\rceil$ balanced consecutive chunks of lengths at most $b=\lceil(\log n)^2\rceil$. Fix an integer $D\ge2$, independent of $n$. Give each chunk one of $D$ colors. A rank band is called good if all distinct chunks containing its ranks have distinct colors. If several of its ranks lie in a single chunk, they share that chunk's color and cause no conflict. By independent uniform coloring and linearity of expectation, there is a coloring with at most $q\binom m2/D$ bad rank bands. Fix such a coloring separately for each target.

For each good band, list its ranks by increasing chunk color, reading positions inside any one chunk from left to right. This gives a local order $\rho\in S_m$. Optimize the band by the online rule for this order. For each bad band use the static rule which accepts each rank in its own fixed subinterval of width $1/m$. The latter waits have mean $m$ per request, and this rule has no dependence between requests. For every position, record the unconditional mean cost of its assigned request: $\mu_{\rho,j}$ in a good band, $m$ otherwise. Thus the sum of all recorded means is bounded by

$$
q\left(B_m + \frac{\binom m2}{D}m^2\right).
$$

Allocate chunk $i$ a horizontal strip of integer width $H_i=\lceil M_i+\theta b\rceil$, where $M_i$ is the sum of its recorded means and $\theta>0$ is fixed. Lay these strips consecutively in *position order*, starting at zero. Their total width is at most

$$
q\left(B_m+\frac{\binom m2}{D}m^2\right)+\theta(n+b)+r .
$$

There is no requirement to *compute* the chosen embeddings in position order. Compute chunks by increasing color, scanning left to right inside each chunk. The physical strips are disjoint and are already in the required position order. When a request in a good band depends on earlier choices of that band's rule, those choices are either earlier in this very chunk or in chunks of lower color. Sharing a color introduces no dependency between distinct chunks. Points of a bad band satisfy the correct relative order by construction. If all chunks finish in their allotted strips, these points together embed the target.

## A local timeout certificate

For each chunk $i$, include the chunks holding earlier requests of all good bands used by $i$, then their own prerequisites, and so on. Count cross-chunk prerequisites only. There are at most $m b$ direct prerequisites and each step strictly decreases color. Hence the closure contains at most $H=1+mb+\cdots+(mb)^{D-1}$ chunks. Describe this local test by the participating words of at most $b$ band labels with their local ranks and rule types, colors, integer horizontal strip starts and widths, and their dependency links. Include the complete rank order $\rho$ and the local request index for each good-band request; these have only $O_m(1)$ possibilities per request. Restrict to descriptions obtained from valid plans. All starts are $O_{m,D,\theta}(n)$, all widths are $O_m(b)+\theta b+1$, and the number of different descriptions across all targets is at most

$$
\exp\!\left(O_{m,D,\theta}\big(H b \log n+ H^2\log(H+1)\big)\right).
$$

For example, this count follows by listing every participating chunk independently, naming its strip and word, then giving an arbitrary directed graph on the listed chunks. In particular the logarithm of the number is a fixed power of $\log n$. A test times out if any chunk in its closure cannot finish before its strip ends. A timeout depends only on the Poisson points in the listed strips and the bands named in the corresponding words.

At one fixed placement a test times out with probability at most $H e^{-c b}$ for some $c=c(m,\theta)>0$. Here is a coupling that avoids conditioning on an earlier chunk finishing early. Independently extend each physical strip's process to an infinite stream in its own private horizontal time coordinate. Generate all chunks of the closure in color order on these untruncated streams. Until a chunk overruns, this agrees with the physical test. Within each chunk the strong Markov property of its fresh marked Poisson streams gives a fresh mean-one exponential clock divided by the current acceptance width and an independent uniform mark on the acceptance interval. Equivalently, assign each request independent clock and uniform mark seeds. The width and chosen mark depend on the seeds of earlier requests of its own rank band only. This last representation follows inductively in color order, including the order of requests within a chunk. It shows that different bands give independent vectors of waiting times even when their requests interleave. The same law holds for the included prefix of each good band's order, since the prerequisite closure contains all its earlier requests. In particular the expected total time for chunk $i$ is exactly $M_i$.

Within one chunk, group the waits by rank band, giving at most $b$ independent summands. Each summand is bounded in the seed representation by the sum of at most $m$ independent exponentials of rate $\min(\lambda_m,1/m)$. The centered summands thus have moment generating functions bounded by $\exp(K_m t^2)$ for $|t|\le t_m$, uniformly over their finitely many types. Exponential Markov with a sufficiently small constant $t=t(m,\theta)>0$ bounds the probability that their sum exceeds $M_i+\theta b$ by $e^{-cb}$. A union bound over the closure proves the claimed timeout estimate. Distinct chunks' timeout events need not be independent.

## Two common translations

Fix $s=\lceil\theta n\rceil$. Make the host rectangle large enough for $s$ integral vertical band shifts and $s$ integral horizontal time shifts, taking $q+s$ physical bands and horizontal width the uniform bound for total strip width above, rounded up, plus $s$. All $s^2$ pairs of shifts fit every plan. Run a unit intensity Poisson process on this rectangle.

Treat each integer time interval in a single physical rank band as one cell. Its entire Poisson configuration is independent of the other cells. A single local timeout test at zero shift uses a deterministic support $S$ of at most $A=O_{m,D,\theta}(H b^2)$ such cells. Under a shift $v$ it uses $S+v$, with exactly the same timeout probability. Any translate meets at most $A^2$ translates, since intersection implies the shift difference belongs to $S-S$.

Set $M=\lfloor s^2/(2r)\rfloor$. If a description has at least $M$ bad placements, greedily extracting disjoint supports from those placements gives at least $h_0=\lfloor M/(A^2+1)\rfloor$ mutually independent bad tests. The number of choices of $h_0$ candidate placements is at most $(s^2)^{h_0}$. For all sufficiently large $n$, that description therefore has probability at most

$$
 (s^2 H e^{-c b})^{h_0} \le \exp(-c b h_0/2)
$$

of having $M$ bad placements. Since $r\asymp n/b$, $M\asymp nb$ and $A$ is a fixed power of $\log n$, this is at most $\exp(-n/(\log n)^{O_{m,D,\theta}(1)})$. The same bound, with a possible increase of the exponent of the logarithm, holds after taking the union over all local descriptions counted above.

On the complementary event, choose **any** target, its coloring and its plan. The union of its $r$ sets of bad placements has size at most $rM\le s^2/2$. Thus a single common placement works for all its chunks. When different local tests re-embed a lower-color prerequisite at that common placement they make the same choices, because the rules are deterministic functions of the same points and the same earlier prerequisites. The target embeds, simultaneously for every target.

## Returning to fixed size

The expected total number of Poisson points, divided by $n^2$, is at most

$$
\left(\frac1m+\theta+o(1)\right)
\left(\frac{B_m}{m}+\frac{m\binom m2}{D}+2\theta+o(1)\right).
$$

First choose $D$ sufficiently large, then $\theta>0$ sufficiently small, so that this coefficient is strictly below the prescribed $C>B_m/m^2$. Conditional on its point count, coordinate ranks of the rectangular Poisson process give a uniform permutation. Couple this process and the fixed-length host using initial segments of one iid sequence of uniform planar points. The Poisson upper tail above $\lceil Ck^2\rceil$ is exponentially small in $k^2$, and adding points preserves every previous pattern. This proves the stated result. The certified numerical bound $c_+\le0.50568$ and the convergence $B_m/m^2\to c_+$ are Theorem 1.5 in the cited online-embedding paper.

For $m=2$ no dynamic program is needed. When the first processed rank must be below its mate, accept in the bottom $2/3$ of its band and record the normalized location $U$; reflect when it must be above. The first waiting time has mean $3/2$. The second has conditional mean $1/(1-U)$, giving total mean $A=(3/2)(1+\log 3)$. The same transfer thus proves universality at every coefficient greater than $A/4<0.787$. The first processed rank can have the *later* horizontal position, because its chunk has its own physical window. This freedom is what allows all differently colored pairs to use that rule.

Chen and Wang's shifted short-tuple method is the starting point for the simultaneous estimate. Their Section 4.1 obtains every coefficient greater than one with one band per rank, and Section 4.2 identifies the barrier for those prescribed single-band searches. The argument above groups ranks, transmits previous choices through a bounded number of colors, and uses two translations of a complete local computation. [Chen and Wang, §§3–4](https://arxiv.org/html/2610.13530v2)

## A prescribed family containing almost every target

For every fixed $C>0.49967$, there is a deterministic family $\mathcal F_k\subseteq S_k$ of size $(1-o(1))k!$ such that a uniform host of length $\lceil Ck^2\rceil$ contains every member simultaneously with high probability. The constant here uses $c_{\rm typ}$, the limit of the average optimal online time divided by $m^2$, in place of its worst-case counterpart. [Altschuler, Dubroff and Tikhomirov, Theorem 1.5](https://arxiv.org/html/2608.19050v1)

Indeed, hold $m$ fixed. For arbitrary $k$ put $n=m\lceil k/m\rceil$ and extend each target by appending the increasing list $k+1,\ldots,n$ on the right. Use the balanced chunks of these $n$ positions. Set the final packet of $m$ ranks aside in every case, including $k=n$. Every other packet has only original ranks. Call such a packet crowded if two of its positions fall in one horizontal chunk. Under the uniform distribution on the original $k$-permutation, any two ranks in one of these packets occupy uniformly random distinct positions in $[k]$; their chance of lying in one chunk is at most $(b-1)/(k-1)$. The expected fraction of crowded packets is at most $\binom m2(b-1)/(k-1)$. By Markov's inequality, all but an $o(1)$ fraction of targets have at most $q(b/k)^{1/2}$ crowded packets. Take this latter set as the deterministic family. For any member, use the static rule on its final packet and all its crowded packets. Color the chunks independently and uniformly, applying the good-band rule to the remaining packets whenever all their colors differ. For each remaining packet, conditional on all its colors being distinct, its rank request order is exactly uniform in $S_m$ by exchangeability. Write $\bar B_m=(m!)^{-1}\sum_{\rho\in S_m}\beta(\rho)$. The unconditional mean over colorings of the total cost of the plan is at most
$$
 q\left(\bar B_m + \big(o(1)+\tbinom m2/D\big)m^2\right).
$$
The $o(1)$ term is at most $(b/k)^{1/2}+1/q$, accounting also for the final packet. Some coloring attains the displayed bound for each target. The same descriptor estimate applies with the smaller bound for the host width. Taking $m$ sufficiently large so that $\bar B_m/m^2<C$, then $D$ large and $\theta$ small, leaves a strict margin below $C$. Thus the Poisson process fits in $\lceil Ck^2\rceil$ points with high probability since $n/k\to1$. Every selected embedding of a padded target contains its original $k$-pattern. This proves the corollary for all $k$.


### Size of the exceptional family

For any fixed $C>c_{\mathrm{typ}}$ the same proof gives a deterministic family of size at least
$(1-\exp(-\Omega_C(k\log k)))k!$. To see this, choose $m$ so that
$\bar B_m/m^2<C$. Choose a sufficiently small fixed $\alpha>0$ so that treating
$\alpha q$ packets by the static rule fits in the strict margin. Exclude the targets
with at least $j=\lceil\alpha q\rceil$ crowded packets among the original ranks
outside the final packet. We may assume $2j<k/2$ for large $k$.

If $j$ designated packets are crowded, choose one pair of ranks per packet whose
positions belong to the same chunk. For fixed designated pairs, expose their
positions one pair at a time in a uniform target. Conditional on the earlier
positions and the first member of the current pair, the second member is uniform
among at least $k-2j$ remaining positions. At most $b-1$ are in the required
chunk. The exceptional fraction is at most
$$
\binom qj\binom m2^j\left(\frac{b}{k-2j}\right)^j
\le \exp(-\Omega_{C}(k\log k)).
$$
Here $m$ and $\alpha$ are fixed and $b=\lceil(\log n)^2\rceil$. Apply the preceding
argument to this family with a static cost for the crowded packets and then choose
$D$ and $\theta$ as before.
