# A sufficient criterion for three-branch-point passports of orders 2 and 3

**Proposition.** Let $A=(2^a,1^f)$, $B=(3^b,1^g)$ and $C=(L,c_1,\ldots,c_t)$ be partitions of the same positive integer $d$, with $f,g\ge1$. Suppose their defects sum to $2d-2+2h$ for an integer $h\ge0$. If

$$
E=\sum_{i=1}^t\max(c_i-2,0)\le f+g-2+\mathbf{1}_{r>0},\qquad r=\#\{i:c_i=1\},
$$

there are permutations $x,y$ of types $A,B$ such that $xy$ has type $C$ and $\langle x,y\rangle$ is transitive. Composition applies $y$ first. The required third permutation is $(xy)^{-1}$.

For example, $f=g=1$ and $C=(9,3,1)$ give $E=1$, exactly the allowed bound when $r>0$. One distinguished width $L$ may thus be accompanied by arbitrarily many widths 1 and 2, in every genus allowed by the hypotheses. Choosing a largest part as $L$ gives the least value of $E$.

## Constructing one face

Call a cycle of $xy$ a face. First construct a one-face pair with $F$ fixed darts of $x$, $G$ fixed darts of $y$, and genus $h$, for any $F,G\ge1$. Start with one dart fixed by both permutations and mark it as an $x$-fixed dart.

At a marked dart $z$, introduce three new letters $u,v,w$, pair $z$ with $u$ in $x$, and append $(u\,v\,w)$ to $y$. Leave $v,w$ fixed by $x$. In the old product, the predecessor $y^{-1}(z)$ maps to $z$. In the new product its path to $z$ passes through $u,v,w$. This raises $F$ by one. To raise $G$ by one instead, introduce a fourth letter $q$ fixed by $y$ and pair $w$ with $q$ in $x$. The path then runs through $u,v,q,w$, raising $G$ and preserving $F$. Mark $v$ in either case. Apply these operations $F-1$ and $G-1$ times respectively.

To raise the genus, identify a marked $x$-fixed dart with letter 0 and introduce letters 1 through 12. On these letters use the transpositions

$$
(0\,6)(1\,7)(2\,11)(3\,12)(4\,10)(5\,9)
$$

for $x$, leaving 8 fixed. Append $(1\,2\,3)(4\,5\,6)(7\,8\,9)(10\,11\,12)$ to $y$, preserving its old action on 0. In isolation, with $y(0)=0$, the product is the cycle

$$
(0\,6\,10\,2\,12\,4\,9\,1\,11\,3\,7\,8\,5).
$$

In the insertion the old arrow ending at the marked dart now visits the twelve new letters in this order before it reaches the marked dart. This preserves the fixed-point counts and the one face and increases the degree by 12. Mark 8 and repeat $h$ times. The core has degree $3F+4G-6+12h$ and genus $h$ by Riemann–Hurwitz.

## Prescribing the other faces

Put $r=\#\{i:c_i=1\}$. Choose nonnegative $u,v$ with $u+v=E$, $u\le f-1$, and $v\le g-1+\mathbf{1}_{r>0}$. Use the one-face construction with $F=f-u$ and $G=g+r-v$. If $r=0$ then $G\ge1$. If $r>0$ then $G\ge r\ge1$. Thus the core construction always applies and has enough $y$-fixed darts. Reserve $r$ of them for monogons.

For each $m=c_i\ge2$, introduce $3m$ letters $F_j,E_j,P_j$, where $j\in\mathbb{Z}/m\mathbb{Z}$. Give $y$ the cycles $(F_j\,E_j\,P_j)$ and pair $E_j$ with $F_{j+1}$ in $x$. Pair $P_0$ with a marked old $x$-fixed dart $z$. Keep $P_1$ fixed under $x$ as the new marked dart. Each remaining $P_j$ either stays fixed under $x$, or is paired under $x$ with a fresh $y$-fixed leaf. Across all polygons, use the first choice $u$ times and the second $v$ times. There are exactly $E$ such ports.

The product sends $F_j$ to $F_{j+1}$, giving the new $m$-cycle. The old arrow from $y^{-1}(z)$ to $z$ now passes through $P_0,E_{m-1}$ and through the ports and $E$-darts in reverse cyclic order until $E_0$ maps to $z$. At a port with a leaf, the path visits the leaf before the port. This accounts for all remaining new letters. Each operation inserts one face of length $m$, preserves every previously inserted face, and keeps the new mark on the original face.

At each reserved $y$-fixed dart $v_0$, introduce two letters $s,t'$. Append $(s\,t')$ to $x$ and replace the fixed point $v_0$ of $y$ by $(v_0\,s\,t')$. The product now fixes $s$, while the old arrow from $v_0$ to $x(v_0)$ passes through $t'$. All core darts remain on the original face throughout.

Every new dart is joined to an old one by $x$- or $y$-moves, so the generated action remains transitive. The output has $f$ fixed $x$-darts and $g$ fixed $y$-darts. Write $S=\sum_i c_i$, so $S=2t-r+E$. Polygon insertions and monogons add $3(S-r)+v+2r$ darts. The final degree is therefore

$$
3(f-u)+4(g+r-v)-6+12h+3(S-r)+v+2r=3f+4g+6t-6+12h=d.
$$

The last equality follows from $2a+f=3b+g=d$ and the assumed defect sum, which give $b=f+g+2t-2+4h$. All nonfixed cycles of $x,y$ have lengths 2 and 3 respectively. Consequently their cycle types agree with $A,B$. The only unassigned face has length $d-S=L$. This proves the proposition.

## Scope and checks

The companion polygons.py constructs the two permutations, checks all three cycle types, and computes the orbit of one letter to verify transitivity. It also exercises genera 0 through 9 on a family whose nondistinguished face lengths are $1,1,2,2,3,4,5$.

The one-face realization is classical. Boccara classifies transitive products with one nontrivial cycle and any number of fixed points. Millington and Stothers use permutation and coset-diagram constructions for modular subgroups, where the lengths of the cycles of $xy$ are the cusp widths. Attaching a polygon by pairing its free port with the free dart of the core is an instance of Stothers's Joining Lemma (Lemma 6). Tiwari and Reddy discuss the prescribed cusp-width problem in Section 5. Historical priority for the precise sufficient condition in this proposition remains unverified. [Boccara](https://doi.org/10.1016/0012-365X(82)90282-5) · [Stothers, 1974](https://doi.org/10.1017/S0305004100048362) · [Stothers, 1978](https://doi.org/10.1017/S0017089500003347) · [Stothers, Joining Lemma](https://doi.org/10.1017/S0017089512000298) · [Tiwari and Reddy](https://doi.org/10.1090/conm/811/16250)
