## Meaning of the conditional resolvent tests

Burdzy and Kendall ask an existence question about two continuous reflected Brownian motions on a common probability space, with no initial positions prescribed. Their joint law is a probability measure on pairs of continuous paths. [Burdzy, *My favorite open problems*, Problem 7](https://sites.math.washington.edu/~burdzy/open_mathjax.php)

Let $D\subset\mathbb R^d$ be bounded and open, $m$ be Lebesgue measure restricted to $D$, and $T_t$ be the Markov semigroup of the closed form

$$
 \mathcal E(u,v)=\tfrac12\int_D\nabla u\cdot\nabla v\,dm,
 \qquad \mathcal D(\mathcal E)=H^1(D).
$$

This works on domains with cracks. Burdzy and Chen use the Euclidean projection of the reflecting diffusion for the full Sobolev form on the Martin–Kuramochi compactification. They explain that the projection is a continuous Markov process and can fail to be strong Markov at the boundary of a slit. [Burdzy and Chen, *Discrete approximations to reflected Brownian motion*, §1, PDF p. 5](https://arxiv.org/pdf/math/0611114)

**From resolvents to transitions.** For any bounded Borel $h$, positive $\lambda$, and positive $s$, the weak equation in the statement defines a unique $L^2(m)$ class $R_\lambda h$ by coercivity on $H^1(D)$. This is the resolvent of $T$ by the representation theorem for closed symmetric forms. The semigroup is Markov, hence $\|R_\lambda h\|_\infty\le\|h\|_\infty/\lambda$. There is a bounded Borel representative on $D$, extended by zero outside $D$. Thus the universally quantified bounded Borel resolvent tests exist for every bounded $h$.

Fix an event $B$ in the past of $X$ through $s$. Write $\nu(dx)=\mathbb P(B,X_s\in dx)=g(x)m(dx)$. The density $g\in L^1(m)$ exists by the positive-time absolute continuity clause. For bounded continuous $h$, the test says that the Laplace transforms of

$$
 F(t)=\mathbb E[\mathbf1_B h(X_{s+t})],
 \qquad G(t)=\int_D g(x)T_t h(x)\,dm(x)
$$

coincide at every $\lambda>0$. Indeed, the Laplace integral of $T_t h$ is $R_\lambda h$ in $L^2(m)$, and the scalar identity against $g$ extends from $L^2(m)$ densities by $L^1$ approximation and the Markov bound. Path continuity gives continuity of $F$. Strong continuity of $T$ on $L^2(m)$ and the same density approximation give continuity of $G$. Uniqueness of the Laplace transform therefore implies $F(t)=G(t)$ at every $t>0$. Bounded continuous tests determine finite Borel measures, so this determines the conditional transitions of $X$ on its own natural filtration. Conversely those transitions give every stated resolvent identity by Fubini and the resolvent formula. Any Borel representative of the resolvent class gives the same identity because $\nu\ll m$.

The transitions determine every finite-dimensional law after an arbitrary deterministic $a>0$. Finite-dimensional laws determine the probability law on continuous paths. For the existential shy-coupling problem, omitting a separate transition test at the starting instant loses no witnesses. The shift by $a$ of any qualifying pair retains the lower distance bound on the original positive-probability event. If the original pair obeys a state map at every time, the shifted pair obeys it too. The shifted law has an absolutely continuous initial marginal, and the conditional transitions hold even at its time zero by the test at the original time $a$.

Fukushima's Theorem 2(ii)(a) gives $\mathbb P_x(X_t^*\in H)=\int_{H\cap D}p(t,x,y)\,dy$ on the compactification for $t>0$, including admissible boundary starts. The projected process agrees with $X^*$ on the interior, so it has the same positive-time density. No choice among entrance laws at an exceptional Euclidean boundary point is needed for either existence assertion. [Fukushima, *A construction of reflecting barrier Brownian motions for bounded domains*, Theorems 1(v) and 2(ii)](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-00401-17.pdf)

**Borel state maps on canonical continuous path space.** Suppose the canonical path-pair law gives almost-sure, simultaneous equality $Y_t=f(X_t)$ for all $t$, with arbitrary set function $f$. The almost-sure assertion supplies a measurable conull subset of good path pairs. By inner regularity choose compact subsets $K_n$ of it whose union has probability one. For integers $n,m>0$, the image

$$
 G_{nm}=\{(p_1(t),p_2(t)):p\in K_n,\ 0\le t\le m\}
$$

is compact by joint continuity of evaluation on path space. It lies in the graph of $f$. First-coordinate projection is consequently a continuous bijection of $G_{nm}$ onto a compact subset $S_{nm}\subset\mathbb R^d$. Its inverse is continuous, so $f|_{S_{nm}}$ is continuous. The restrictions agree on overlaps and define a Borel map on $\bigcup_{nm}S_{nm}$; extend by any fixed value elsewhere. All the selected paths obey this Borel replacement at all times. This establishes the equivalence of a set function and a Borel state map for the canonical path-law statement.
