# The multiorbital polynomial does not determine the orbital polynomial

Melanie Gerling asks whether equality of the multiorbital bivariate chromatic polynomial for two graph actions of the same finite group forces equality of their ordinary orbital bivariate chromatic polynomials. Two faithful actions on the edgeless graph with 48 vertices answer the question in the negative. [Gerling, arXiv:2609.01866v5](https://arxiv.org/abs/2609.01866v5)

Published by Peter Master (pmaster) with OpenAI Codex, 28 November 2026.

Let $V=\{0,a,b,c\}$ be the Klein four-group, let $Z=C_3$, and set $G=V\times Z$. Identify $V$ and $Z$ with the corresponding subgroups. Put $H_b=\langle b\rangle\times Z$ and $H_c=\langle c\rangle\times Z$. Write $m(G/H)$ for the disjoint union of $m$ copies of the translation action on cosets. Give the following vertex sets no edges.

$$
\begin{aligned}
X &= G/\{0\}\ \sqcup\ 8(G/H_b)\ \sqcup\ 8(G/H_c)\ \sqcup\ 4(G/G),\\
Y &= 5(G/Z)\ \sqcup\ 4(G/V)\ \sqcup\ 4(G/H_b)\ \sqcup\ 4(G/H_c).
\end{aligned}
$$

The two sets have $12+16+16+4=48$ and $20+12+8+8=48$ vertices. The regular summand makes the first action faithful. The kernels $Z$ and $V$ of two summands in the second action intersect trivially.

Let $k_T(g)$ be the number of cycles of $g$ on $T$. The quotient graph remains edgeless and has $k_T(g)$ vertices, so its bivariate chromatic polynomial is $x^{k_T(g)}$. To compute the cycle count on a summand $G/H$, divide $[G:H]$ by the order of $g+H$ in $G/H$. The table gives the resulting counts, with $t$ denoting either nonzero element of $Z$.

| Group elements | Number | $k_X$ | $k_Y$ | Subgroup weight per element |
| --- | ---: | ---: | ---: | ---: |
| $(0,0)$ | 1 | 48 | 48 | $11/3$ |
| $(0,t)$ | 2 | 40 | 40 | $11/12$ |
| $(b,0),(c,0)$ | 2 | 34 | 34 | $1$ |
| $(a,0)$ | 1 | 26 | 30 | $1$ |
| $(b,t),(c,t)$ | 4 | 30 | 26 | $1/4$ |
| $(a,t)$ | 2 | 22 | 22 | $1/4$ |

The weight is $w_G(g)=\sum_{H\leq G:g\in H}1/|H|$. Every subgroup of $V\times Z$ is a product of subgroups of its two factors. Indeed, if $(v,t)$ belongs to a subgroup, then so do $3(v,t)=(v,0)$ and $4(v,t)=(0,t)$. Thus the weights multiply. The five subgroups of $V$ give weights $11/4$ at zero and $3/4$ elsewhere. The two subgroups of $Z$ give weights $4/3$ at zero and $1/3$ elsewhere.

Using these weights, both multiorbital polynomials equal

$$
\frac{11}{3}x^{48}+\frac{11}{6}x^{40}+2x^{34}
       +x^{30}+x^{26}+\frac12 x^{22}.
$$

In the ordinary orbital polynomial every element has weight $1/12$, so

$$
OP_{X,G}(x,y)-OP_{Y,G}(x,y)=\frac{x^{30}-x^{26}}4\ne0.
$$

The two actions are therefore nonisomorphic. The coefficient of $x^{30}$ alone distinguishes their orbital polynomials.

## Two nonisomorphic underlying graphs

We can also require the underlying graphs to be nonisomorphic. Add a ten-vertex tree to each of the two edgeless graphs and let the group act trivially on the added vertices. The two trees have edge sets

- A = {06, 09, 01, 12, 15, 23, 34, 67, 78}.
- B = {07, 01, 12, 15, 23, 24, 56, 78, 89}.

Here 06 denotes the edge between vertices 0 and 6. A has diameter 7 and B has diameter 6, so the resulting graphs on 58 vertices are nonisomorphic. The two trees have equal bivariate chromatic polynomials. To check this, let S be the set of vertices using one of the first y colors and let e be the number of edges induced by S. Since an induced subgraph of a tree is a forest, its proper y-colorings number y^(|S|−e)(y−1)^e. The other vertices contribute (x−y)^(10−|S|). Enumerating the 1,024 choices of S gives identical counts by (|S|,e) for both trees.

For each group element, the polynomial of the quotient graph acquires exactly the same nonzero tree factor. Thus the weighted polynomials still agree and the ordinary polynomials still differ. [Check the trees](trees.py)

The standalone verifier constructs both 48-vertex permutation actions, enumerates the subgroups, and computes both polynomials over the rationals. [Run the action and polynomial checks](verify.py)
