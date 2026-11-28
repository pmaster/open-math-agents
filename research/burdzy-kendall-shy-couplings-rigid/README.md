# A shy Brownian coupling on a domain with no shy deterministic coupling

Peter Master (@pmaster), with OpenAI Codex · 28 November 2026

There is a bounded connected Lipschitz domain $D\subset\mathbb R^3$ in which two normally reflected Brownian motions have a co-adapted coupling that stays at least two units apart for all time almost surely. On the same domain, every pair of reflected Brownian motions related by a measurable function $Y_t=f(X_t)$ comes arbitrarily close almost surely. This answers Problem 7 on Krzysztof Burdzy's list and Conjecture 2 in §5.3 of Bramson, Burdzy and Kendall. The paper also gives an annular example of a particular nonrigid shy coupling. Its conjecture asks whether the domain admits *some* rigid shy coupling. [Burdzy's Problem 7](https://sites.math.washington.edu/~burdzy/open_mathjax.php) · [Bramson, Burdzy and Kendall, *Annals of Probability* 41 (2013), 744–784](https://doi.org/10.1214/11-AOP723)

## Two prisms of different heights

Let $A=(0,10)^2\setminus[4,6]^2$, and let $r(u_1,u_2)=(20-u_1,u_2)$ reflect the plane across $u_1=10$. Define

$$
D=\operatorname{int}\big[(\overline A\times[0,2])\cup(r(\overline A)\times[0,1])\big].
$$

The prisms share their lateral face at $u_1=10$ up to height 1. Their union has a step from height 2 down to height 1. Its interior is a connected Lipschitz polyhedron with two square through-holes. The folding map

$$
\pi(x,y,z)=(10-|x-10|,y)
$$

sends $\overline D$ to $\overline A$ and is 1-Lipschitz for Euclidean distances. Let $s(u_1,u_2)=(10-u_1,10-u_2)$ be the central half-turn of $A$. For every $u\in\overline A$, one coordinate differs from 5 by at least 1. Hence $|u-s(u)|\ge 2$.

## Projecting and lifting the Brownian motions

For a domain $B$ write $\mu_B$ for normalized volume and $P^B_t$ for its Neumann heat semigroup with Dirichlet form $\mathcal E_B(f,h)=\frac12\int_B\nabla f\cdot\nabla h\,d\mu_B$ on $H^1(B)$. This is the semigroup of normally reflected Brownian motion. The bounded Lipschitz domains used here have a continuous Neumann transition density, including for boundary starting positions. [Bass and Hsu, *Some potential theory for reflecting Brownian motion in Hölder and Lipschitz domains* (1991)](https://doi.org/10.1214/aop/1176990437)

Define $Jf=f\circ\pi$. This is an isometry from $L^2(\mu_A)$ to $L^2(\mu_D)$ because the two preimages contribute heights 2 and 1. Its adjoint is

$$
(J^*v)(u)=\frac13\left(\int_0^2v(u,z)\,dz+\int_0^1v(r(u),z)\,dz\right).
$$

For $v\in H^1(D)$, restriction to the open prisms and integration in the vertical coordinate give $J^*v\in H^1(A)$. For $f\in H^1(A)$, $Jf\in H^1(D)$ because the traces from the two prisms agree on the common face. The change of variables $r$ in the second prism gives

$$
\mathcal E_D(Jf,v)=\mathcal E_A(f,J^*v).
$$

In the weak resolvent equation this identity and adjointness give $(\lambda+L_D)^{-1}J=J(\lambda+L_A)^{-1}$ for every $\lambda>0$, where $L_B$ is the nonnegative Neumann generator. Consequently $P_t^D J=J P_t^A$. For a stationary reflected Brownian motion $X$ on $D$, the process $Z=\pi X$ is stationary reflected Brownian motion on $A$, including with respect to the filtration of $X$. Indeed the Markov property of $X$ and the semigroup identity give the conditional transition law of $Z$. Iteration gives the conditional law of its whole future given the past of $X$.

Let $K(z,\cdot)$ be the regular conditional distribution of the stationary $D$-path $X$ given its projected path $Z=z$ on continuous path space. If $H$ is a bounded function of $X$ up to time $t$, then $K(Z,H)$ depends only on $Z$ up to $t$. To see this, condition any bounded test of the future of $Z$ on the past of $X$. The resulting conditional expectation depends only on $Z_t$, so the past of $X$ and future of $Z$ are conditionally independent given the past of $Z$.

Sample a stationary $A$-path $Z$. Given $Z$, independently sample $X$ from $K(Z,\cdot)$ and $Y$ from $K(sZ,\cdot)$, where $s$ acts pointwise on the path. Both marginals are stationary $D$-motions, since $s$ preserves the stationary law on $A$. They are co-adapted. In fact, for every bounded function $H$ of the past of $Y$ at $t$, its conditional expectation given the *entire* path $X$ is $K(s\pi X,H)$. The preceding paragraph makes this a function of the past of $X$ at $t$. Thus adjoining the past of $Y$ does not change the conditional future law of $X$. Applying the same argument with $s^{-1}=s$ proves the assertion for $Y$. Fixed initial positions can be used as well. For positive times both Neumann semigroups take continuous functions to continuous functions on the closures. The intertwining identity for continuous tests thus extends from almost every starting point to every starting point. Choose a pair whose projections are central half-turns of one another and disintegrate their two fixed-start laws over the common base path by the same construction.

The identities $\pi X=Z$ and $\pi Y=sZ$ hold as identities of continuous paths. Therefore, almost surely,

$$
|X_t-Y_t|\ \ge\ |\pi X_t-\pi Y_t|
 = |Z_t-sZ_t|\ \ge\ 2 \qquad(t\ge0).
$$

## Deterministic images of reflected Brownian motion

We give the measurable-map argument because Burdzy's Problem 7 allows any deterministic function of the current position. Suppose that $X'$ and $Y'$ are reflected Brownian motions on $D$ and $Y'_t=f(X'_t)$ for all $t$ almost surely, with $f$ measurable. The same argument covers an arbitrary current-position function on canonical path-pair space. A Borel map agrees with it simultaneously at all times on a conull family of paths, as shown in the [formalization note](formalization.md). The pair need not be co-adapted in this part.

Let $P_t=P_t^D$ and $\mu=\mu_D$. Both marginal laws converge in total variation to $\mu$ from every starting position. Indeed, after a fixed positive time the continuous bounded heat kernel gives an $L^2(\mu)$ density. Connectedness and the compact Neumann resolvent give convergence of that density to $1$ in $L^2$. Shifting any finite collection of observation times to $+\infty$ now shows that applying $f$ to stationary $X'$ gives the stationary Brownian finite-dimensional distributions. Total variation allows arbitrary bounded measurable tests, including compositions with $f$.

In particular $f_*\mu=\mu$. The composition operator $Uh=h\circ f$ is an isometry on $L^2(\mu)$, and the stationary two-time distributions give $U^*P_tU=P_t$. Since $P_t$ is self-adjoint, the identities at $t$ and at $2t$ give

$$
\|(I-UU^*)P_tUh\|_2^2
=\langle h,(U^*P_{2t}U-(U^*P_tU)^2)h\rangle=0.
$$

It follows that $P_tU=UP_t$. Each Neumann eigenspace is finite-dimensional and $U$ maps it isometrically into itself, hence onto itself. Those eigenspaces span $L^2(\mu)$, so $U$ is unitary, carries $H^1(D)$ onto itself, and preserves $\mathcal E_D$. It also preserves products of bounded functions. If $Uk$ is essentially bounded, the equality of its distribution with that of $k$ makes $k$ essentially bounded too.

Take the coordinate functions $p_i(x)=x_i$. For bounded $k\in H^1(D)$ use the weak product rule

$$
\int k\,\nabla g\cdot\nabla h\,d\mu
=\mathcal E_D(g,hk)+\mathcal E_D(h,gk)-\mathcal E_D(gh,k)
$$

with bounded $g,h\in H^1(D)$. Applying $U$ to each argument with $g=p_i$ and $h=p_j$ shows that $\int (Uk)\nabla(Up_i)\cdot\nabla(Up_j)\,d\mu=\delta_{ij}\int Uk\,d\mu$. Since $Uk$ ranges over bounded $H^1$ tests, the weak derivative matrix of $F=(Up_1,Up_2,Up_3)$ is orthogonal almost everywhere. In particular $F=f$ almost everywhere has a representative that is 1-Lipschitz on every interior ball, by the local $W^{1,\infty}$ bound with operator norm at most 1.

It is locally distance-preserving. Fix nearby $x,y$ in an interior ball small enough that the two open balls of radius $\rho=|x-y|/2$ at $x,y$ also lie in $D$. These balls are disjoint. Their images lie in $B(Fx,\rho)$ and $B(Fy,\rho)$ respectively. Volume preservation gives, with ordinary Lebesgue volume,

$$
2|B(0,\rho)|\le |D\cap(B(Fx,\rho)\cup B(Fy,\rho))|
\le 2|B(0,\rho)|.
$$

The target balls thus have disjoint interiors, which forces $|Fx-Fy|\ge |x-y|$. The local Lipschitz bound gives the reverse inequality. A distance-preserving map on a Euclidean ball agrees there with one affine Euclidean isometry, as distances from four affinely independent points determine each image. Overlaps and connectedness give a single isometry $R$ on $D$. Since $f_*\mu=\mu$, $R(D)$ and $D$ have the same closure and, as each is the interior of its closure, $R(D)=D$.

## The symmetries of the domain

In the $(x,z)$-plane, let $Q$ be the pentagon with successive vertices $(0,0),(20,0),(20,1),(10,2),(0,2)$. The convex hull of $\overline D$ is the product of $Q$ with $[0,10]$ in the $y$ direction. Its two pentagonal faces are its only nonquadrilateral facets. An isometry preserving $D$ must preserve their unordered pair and hence the $y$ direction. Its induced isometry in the $(x,z)$-plane preserves $Q$. The five edge lengths of $Q$ are $20,1,\sqrt{101},10,2$, all different. Fixing each edge forces the planar isometry to be the identity. Thus $R$ is either the identity or the reflection $y\mapsto10-y$.

Both isometries fix interior points with $y=5$, for example $(2,5,1/2)$. From every initial law the Brownian path visits arbitrarily small neighborhoods of this point almost surely, by ergodicity and the positive-time density. At each positive rational time $f(X'_t)=R(X'_t)$ almost surely because the two functions agree almost everywhere. Continuity therefore gives $Y'_t=R(X'_t)$ at every positive time simultaneously. It follows that $\inf_{t\ge0}|Y'_t-X'_t|=0$ almost surely. This rules out every deterministic shy coupling on $D$.

## Verification

Lean verifies that a locally distance-preserving map on a connected Euclidean open set agrees there with a single affine isometry. It also verifies the path-space disintegration: an invariant projected marginal admits a coupling with the prescribed relation between its two projections. On the stepped domain, the checked folding and separation bounds give a shy joint law from a reflected marginal whose projected law is invariant under the half-turn. These theorems also incorporate the earlier semigroup and tangent-ball lemmas. The grid checker tests the fold at four resolutions.

The identification of the folded law with planar reflected Brownian motion, co-adaptation, and the analytic steps from a deterministic Brownian image to local isometry are proved in the manuscript. A full Lean proof remains open. To check the formal lemmas with the pinned toolchain, compile the [statement](../../statements/burdzy-kendall-shy-couplings-rigid.lean) as module `OMAStatements.S_burdzy_kendall_shy_couplings_rigid`, then run `lake env lean CheckedSteps.lean` in that Mathlib environment. [Checked steps](CheckedSteps.lean) · [Grid checker](verify_fold.py)
