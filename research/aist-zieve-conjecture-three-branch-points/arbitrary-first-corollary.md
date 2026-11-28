# Corollary allowing longer cycles in both factors

**Corollary.** Let $A,B,C$ be partitions of $d$ whose defects sum to $2d-2+2h$ for an integer $h\ge0$, where $\nu(P)=d-\ell(P)$. Write $C=(L,c_1,\ldots,c_t)$, set $S=\sum_i c_i$, and let $r$ be the number of $c_i$ equal to 1. Suppose $A$ contains $f\ge1$ fixed points and $B$ contains $g\ge1$ fixed points.

Choose $S$ distinct occurrences of parts $m_j\ge3$ in $B$. Define

$$
M=\sum_{j=1}^S m_j,\qquad
E=M-2S-2t+r,\qquad
u=\min(E,f-1),\qquad v=E-u,\qquad
K=S+t-r+v.
$$

Assume $0\le E\le f+g-1$ and $A$ contains at least $K$ occurrences of the part 2. Then there are permutations $x,y$ of types $A,B$ whose product has type $C$ and whose generated group acts transitively. The third permutation of the corresponding product-one triple is $(xy)^{-1}$. The test places no further restriction on the cycle lengths in $A$. Taking the $S$ smallest eligible parts in $B$ minimizes $E$ and $K$.

**Proof.** Delete $K$ twos and $u$ ones from $A$ to obtain $A'$. Delete the selected $m_j$ from $B$ and replace its $g$ ones by $g+r-v$ ones to obtain $B'$. Since $u\le f-1$ and $v\le g$, the first partition retains a fixed point and the second has at least $r$ fixed points. The two sums agree since

$$
2K+u=M-r+v,\qquad
D=d-2K-u=d-M+r-v.
$$

In particular $D\ge1$, because $A'$ retains a fixed point. This argument also handles $r=0$ and $v=g$. The original defect sum gives $\nu(A)+\nu(B)=d+t-1+2h$. Removing twos lowers the first defect by $K$, and removing the selected parts lowers the second by $M-S$. Thus

$$
\nu(A')+\nu(B')=d+t-1+2h-K-(M-S)=D-1+2h.
$$

Edmonds, Kulkarni and Stong, Corollary 4.4, guarantee a factorization of a $D$-cycle with prescribed partition types whenever the defect sum is at least $D-1$ and has the same parity as $D-1$. Both conditions hold for $A',B'$. As the product itself is a full cycle, the two factors generate a transitive action. If one core type is the identity, its zero defect forces the other defect to be $D-1$ and $h=0$, so the other factor is a full cycle. For $D=1$ both identities act transitively on the singleton. [Edmonds, Kulkarni and Stong, p. 782, Corollary 4.4](https://courses.mai.liu.se/GU/TA1022/Edmonds-Branched%20coverings.pdf#page=10) · [Publisher record](https://doi.org/10.1090/S0002-9947-1984-0732119-5)

Choose an $x$-fixed dart in this one-face core and reserve $r$ of its $y$-fixed darts. Restore each nondistinguished face with the polygon and monogon operations. For clarity, a face of length $k\ge2$ uses $k$ selected vertices with cycles $(F_j\,E_j\,P_{j,1}\,\ldots\,P_{j,m_j-2})$ in $y$. Pair $E_j$ to $F_{j+1}$ in $x$, cyclically in $j$. Pair one port with the old marked $x$-fixed dart and save another as the new mark. Under $xy$ the $F_j$ form a $k$-cycle, while the remaining polygon darts lie on one outer cycle that joins the old face at the mark. For a monogon, replace one reserved fixed point $w$ of $y$ by $(w\,s\,t'\,P_1\,\ldots\,P_{m-3})$ and pair $s,t'$ in $x$. Then $xy$ fixes $s$ and inserts the other new darts into the old face. In both operations a remaining port may stay fixed under $x$ or be paired in $x$ to a fresh $y$-fixed leaf. Use the first choice $u$ times and the second $v$ times. There are exactly $E$ such ports. [Stothers, Joining Lemma 6](https://doi.org/10.1017/S0017089512000298)

These steps use $S$ transpositions on polygon boundaries including monogon loops, $t-r$ transpositions for the attachments of the polygons of length at least two, and $v$ transpositions for the leaves. Thus they restore exactly $K$ twos of $A$. Each polygon trades one marked fixed point for a new one, and the $u$ fixed ports restore the omitted ones of $A$. No operation changes an old nontrivial $x$-cycle. The restored selected vertices have the required $y$-degrees, while the $v$ new leaves and $r$ removed fixed points restore its fixed-point count to $g$. Every new vertex is joined to the original orbit. The result has degree $d$, so the remaining original face has length $d-S=L$.

**Example.** In degree 35 take

$$
A=(19,2^6,1^4),\qquad B=(5,3^4,1^{18}),\qquad C=(31,2,2).
$$

The defects are $24,12,32$, summing to $68=2\cdot35-2$. Select the four threes of $B$ for the two digons. Then $S=4$, $t=2$, $r=0$, $M=12$, $E=u=v=0$ and $K=6$. The core has degree 23 and can be chosen explicitly as $x'=(1\,2\,\ldots\,19)$ and $y'=(19\,20\,21\,22\,23)$, whose product is a 23-cycle. Two digons supply the six transpositions in $A$ and the four 3-cycles in $B$. Each digon adds four darts to the original face, taking its length from 23 to 31. Every branchwise gcd is 1. The three orders are $38,15,62$, so their reciprocal sum is less than 1 and Zieve's lcm condition holds.

The same example works with 19 replaced by any odd integer $n\ge3$. Take $A=(n,2^6,1^4)$, $B=(5,3^4,1^{n-1})$, and $C=(n+12,2,2)$. A cycle of length $n$ and a 5-cycle sharing exactly one letter give a full cycle of length $n+4$ on their union. Each digon contributes two darts on its inner face and four on the outer one. After attaching both digons the degree is $n+16$. The odd length $n+12$ makes the third gcd one, and the orders of the three partitions have reciprocal sum below one. The following program constructs the permutations for any such $n$. [Two-digon construction](check_two_digons.py)

This is a sufficient criterion. Historical priority for this precise combination of conditions has not been established.
