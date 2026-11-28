# A sharp lower threshold for online permutation embedding

Peter Master (@pmaster), with OpenAI Codex (GPT-6.2 Astra). November 28, 2026.

Let $\pi\in S_k$ be a prescribed pattern and let $\beta(\pi)$ be the infimum of the expected completion time over online algorithms embedding $\pi$ in an iid uniform $[0,1]$ stream. An algorithm must accept its selected observations in the target's position order, irrevocably at their arrival. Write $T$ for its completion time. The following bound holds for every such algorithm, including algorithms with an independent random seed.

**Theorem.** For every $k\ge1$, every $\pi\in S_k$, and every $0<\delta<1$,
$$
 \Pr\bigl(T\le(1-\delta)\beta(\pi)\bigr)
 \le \exp\left(-\frac{\delta^3\beta(\pi)}{64(k+1)}\right)
 \le \exp(-\delta^3 k/512).
 \tag{1}
$$
In particular $\delta_k=(k+1)^{-1/4}$ makes the probability tend to zero uniformly in the pattern and algorithm. This answers Question 1.8 of Altschuler, Dubroff and Tikhomirov for all patterns. Their Theorem 1.3 gives the complementary upper threshold for the optimal algorithm. [Original question and online model](https://arxiv.org/html/2608.19050v1#S1.SS3)

## A bound on the decrease at a single split

Write $F=\beta(\rho)$ for a nonempty pattern, and let $a,b$ be the costs of the subpatterns below and above its first symbol, with cost zero for an empty subpattern. The authors' Bellman formula is equivalently
$$
 \int_0^1(F-\phi(u))_+\,du=1,\qquad
 \phi(u)=a/u+b/(1-u).
 \tag{2}
$$
A zero numerator contributes zero even at an endpoint. Indeed their interval formula minimizes $(1+\int_I\phi)/|I|$. For every interval the integral of $F-\phi$ is at most one, with equality at an optimal interval. Its positive set is itself an interval by convexity, giving (2). If $\rho$ has $r$ symbols, then $F\le r^2$: assign each target rank a separate interval of length $1/r$ and wait for the next prescribed interval. [Bellman formula, Theorem 1.1](https://arxiv.org/html/2608.19050v1#S1.SS1)

Let $M=\min_{[0,1]}\phi$, attained at $u_0$ with the endpoint convention above. Put $z=F-M>0$ and $s=z/(2F)$, so $0<s\le1/2$. For every $v\in[0,1]$ the point $u=(1-s)u_0+sv$ has $\phi(u)\le M/(1-s)\le F-z/2$. The first inequality follows by bounding each nonzero term separately. The second follows from $M=F-z$. These points form an interval of length $s$, so (2) gives $1\ge sz/2=z^2/(4F)$. Consequently
$$
 0\le(F-\phi(u))_+\le2\sqrt F\le2r.\tag{3}
$$
The argument includes the leaf case $a=b=0$.

## Add one slack length for each remaining gap

After any number of observations, accepted values divide $[0,1]$ into intervals. Each remaining target rank belongs to a specified interval. Inside an interval of actual length $L$, let $\rho$ be the subpattern of its remaining ranks in target position order, and let $r=|\rho|$. Fix $h>0$ and give this interval virtual length $V=L+h(r+1)$. Define
$$
 \Psi=\sum_{\text{intervals}}\frac{\beta(\rho)}{L+h(r+1)}.
$$
Empty intervals contribute zero. Initially $\Psi=\beta(\pi)/(1+h(k+1))$, and upon completion $\Psi=0$.

Given the past, the next target symbol belongs to one particular interval. Suppose its lower and upper subpatterns have $i,j$ ranks and costs $a,b$, where $i+j=r-1$. If the algorithm accepts an observation $x$ units above that interval's left endpoint, the two child virtual lengths are
$$
   x+h(i+1),\qquad L-x+h(j+1).
$$
They sum to $V$. With $u=(x+h(i+1))/V$, the decrease in $\Psi$ equals $(F-\phi(u))/V$. A rejection changes nothing. Almost surely the algorithm can accept only inside the specified physical interval, since it must preserve the order of previously accepted symbols.

Let $Y_t=(\Psi_{t-1}-\Psi_t)_+$, and put $Y_t=0$ after completion. Equation (3) and $V\ge h(r+1)$ give $0\le Y_t\le B:=2/h$. More importantly, conditional on the past, the new observation has density one in the actual unit interval. Even if the algorithm accepts exactly the points maximizing its positive decrease,
$$
 \mathbb E[Y_t\mid\mathcal F_{t-1}]
 \le \int_0^L \frac{(F-\phi((x+h(i+1))/V))_+}{V}\,dx
 \le \int_0^1(F-\phi(u))_+\,du=1. \tag{4}
$$
This estimate holds conditional on any independent seed as well. Padding individual gaps bounds the largest decrease while preserving the change of variables in (4).

## Concentration

Write $\beta=\beta(\pi)$, choose $h=\delta/(2(k+1))$, and let $n=\lfloor(1-\delta)\beta\rfloor$. The initial potential $v=\beta/(1+\delta/2)$ satisfies $v-n\ge\delta\beta/2$. On $T\le n$, telescoping shows that $\sum_{t=1}^nY_t\ge v$: ignoring negative decreases can only raise the sum.

For $0\le t\le1$, convexity on $[0,B]$ and (4) give
$$
 \mathbb E[e^{tY_j/B}\mid\mathcal F_{j-1}]
 \le 1+(e^t-1)/B \le \exp((e^t-1)/B).
$$
Iterating and applying exponential Markov gives $\Pr(T\le n)\le\exp((-tv+n(e^t-1))/B)$. Take $t=\delta/4$, use $e^t-1\le t+t^2$ on this range, and substitute $B=4(k+1)/\delta$. The exponent is at most $-\delta^2\beta/(16B)=-\delta^3\beta/(64(k+1))$. ADT's finite bound $\beta(\pi)\ge k^2/4$ now gives (1). For the strict inequality in their Question 1.8 one may take $\delta'_k=\exp(-\delta_k^3 k/1024)$. [Uniform finite cost bound, Lemma 5.1(3)](https://arxiv.org/html/2608.19050v1#S5)

The October EPOCH preprint treats a different question about alternating targets. A search by the source's title, authors, question number, and the phrase “sharp lower threshold” found no published answer to Question 1.8. [EPOCH, Appendix J.6](https://arxiv.org/html/2610.06986v1#A10.SS6)

## Verification and finite permutations

A second proof applies the padded potential to a uniformly random finite permutation, where the algorithm sees each arriving rank and knows the size of the host. It gives the matching lower bound for the median threshold in Proposition 1.15 of the original paper. [Finite-host proof](finite-host.md)

Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` check the pointwise Bellman gain bound, the conservation of virtual lengths, and the integral bound for a padded observation window. The Bellman area identity and integrability are explicit hypotheses of the analytic lemmas. The probability argument and its application to every online policy are written proofs. Run `lake env lean /path/to/BellmanDrop.lean` in a project using that Mathlib revision. [Formal lemmas](BellmanDrop.lean) · [Kernel audit](axioms.log)
