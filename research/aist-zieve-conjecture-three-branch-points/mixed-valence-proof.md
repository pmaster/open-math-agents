# Polygon construction with mixed vertex degrees

## Statement

Let $A=(2^a,1^f)$, let $B$ be any partition containing exactly $g$ ones, and let $C=(L,c_1,\ldots,c_t)$. Assume these are partitions of $d$, that $f,g\ge1$, and that their defects sum to $2d-2+2h$ with integer $h\ge0$. Put $S=\sum c_i$ and $r=\#\{i:c_i=1\}$.

Select $S$ parts $m_j\ge3$ of $B$, counted with multiplicity. If this is possible and

$$
E=\sum_{j=1}^S(m_j-2)-2t+r\le f+g-1,
$$

then a transitive pair $x,y$ of types $A,B$ exists with $xy$ of type $C$. Taking the $S$ smallest eligible parts minimizes the sum. Unselected parts of $B$ may be arbitrary.

For $B=(p^b,1^g)$ with any $p\ge3$, the criterion requires $S\le b$ and $(p-2)S-2t+r\le f+g-1$. For $p=3$, this improves the separate elementary cubic proposition by allowing equality $E=f+g-1$ even when there are no nondistinguished singletons. This is an independently derived sufficient condition. Its historical priority has not been established.

## A one-face core with arbitrary vertex degrees

Let $m_1',\ldots,m_V'$ be positive with sum $D$, and suppose $D-2(V-1)=F+4h$ with $F\ge1$ and $h\ge0$. Form a permutation $y$ with exactly these cycle lengths. Start with the identity for $x$.

For $V\ge2$, choose integers $1\le d_i\le m_i'$ summing to $2(V-1)$. This is possible because the desired sum is at least $V$ and at most $D$. A tree on $V$ vertices with degrees $d_i$ exists by the Prüfer code with $d_i-1$ occurrences of $i$. Use a distinct dart of the $i$th cycle of $y$ at each incident tree edge, and pair the two endpoint darts of each edge in $x$. As tree edges are added, their endpoints belong to different connected components of the current forest. Inductively each component carries a single product cycle. Left multiplying by the new transposition merges the two cycles. After adding the tree, $xy$ is one cycle. For $V=1$ the empty tree already gives this conclusion.

There are $F+4h$ unused darts, all fixed by $x$. Choose four in cyclic order $a,b,c,d$ along $xy$. Pair $a$ with $c$ and $b$ with $d$ in $x$. The first transposition splits the product into two cycles with $b,d$ on opposite sides, and the second rejoins them. Repeat $h$ times. This leaves $F$ fixed darts, all other $x$-cycles are transpositions, and $xy$ is still one cycle. This supplies the needed one-face case directly. It is also a special case of Boccara's classification. [Boccara](https://doi.org/10.1016/0012-365X(82)90282-5)

## Allocating the core

Allocate one selected vertex to each monogon, and $c_i$ selected vertices to each other small face. At every vertex of valence $m_j$ on a nonmonogon, reserve two darts for the boundary and leave $m_j-2$ ports. Use two ports of each polygon in joining it to the core and marking a new site for subsequent insertion. At a monogon, two darts make the loop and one is the original attachment, leaving $m_j-3$ ports. Exactly $E$ discretionary ports remain. In particular $E\ge0$.

Choose $u+v=E$ with $0\le u\le f-1$ and $0\le v\le g$. Use $u$ discretionary ports as fixed points of $x$, and give $v$ ports leaves fixed by $y$. Delete the selected $S$ parts from $B$ and replace its $g$ ones by $G=g+r-v$ ones. This is the core partition. It has $V=\ell(B)-S+r-v$ parts and total $D=d-\sum_j m_j+r-v$. In every case $G\ge r$. Put $F=f-u\ge1$. Choose $u=\min(E,f-1)$ so that $v$ is as small as possible.

The original defect sum gives $a=\ell(B)+t-1+2h$, so $d-2\ell(B)+2=f+2t+4h$. Substituting for $V,D$ now gives

$$
D-2(V-1)=f+2t+4h-\sum_j(m_j-2)-r+v=f-u+4h=F+4h.
$$

If $V=0$, the core partition is empty and $D=0$. Then $G=0$ implies $r=0$ and $v=g$. The allocation forces $u=f-1$ and $F=1$. The displayed identity would give $2=1+4h$, which is impossible. Thus $V,D\ge1$, and the one-face core just proved applies with exactly these parameters. Mark one of its $F$ fixed $x$-darts and reserve $r$ of its $G$ fixed $y$-darts.

## Placing polygons and monogons

For a face of length $k\ge2$, distribute its $k$ selected valences $m_j$ among vertices $j$ modulo $k$. At each vertex append to $y$ the cycle $(F_j\,E_j\,P_{j,1}\,\ldots\,P_{j,m_j-2})$. Match $E_j$ to $F_{j+1}$ in $x$. Attach the first port $P_{0,1}$ to the marked old $x$-fixed dart $z$. Pick a different port to be the new marked $x$-fixed dart. Such a port exists since $k\ge2$ and each vertex has at least one port. Treat the remaining ports as allocated above.

The $F_j$ form a new face because $xy(F_j)=F_{j+1}$. Before joining at $z$, leave the attachment port fixed and inspect the outer cycle of this polygon. From $E_j$, the product visits the ports at vertex $j$ in order (visiting a leaf just before its port when one is present), then maps to $E_{j-1}$. This traverses all the remaining letters once. Joining $z$ to the attachment port left multiplies the separate product by the transposition of two letters on distinct cycles. Thus the outer cycle merges with the original face and the new marked dart lies on that face. This is the permutation form of the coset-diagram join. [Stothers, Lemma 6](https://doi.org/10.1017/S0017089512000298)

For a selected monogon of valence $m\ge3$, replace the fixed point $w$ of $y$ reserved for it by $(w\,s\,t'\,P_1\,\ldots\,P_{m-3})$ on $w$ and fresh letters. Pair $s,t'$ in $x$ and treat the ports according to their allocations. Now $xy$ fixes $s$. The old arrow $w\mapsto x(w)$ is lengthened through $t'$ and all the ports and leaves. This inserts one monogon and preserves the other faces.

All new letters are connected to the old orbit under the generated subgroup. The $x$-fixed count rises by $u$ to $f$, since each polygon consumes one old mark and supplies its replacement. The $y$-fixed count becomes $G+v-r=g$. Every deleted part of $B$ is restored at its selected vertex, so $y$ has type $B$ and the total degree is $d$. The partition of $x$ follows from its fixed count and its being an involution. The original face now has the remaining length $d-\sum_i c_i=L$. This proves the statement.

## Checks and scope

The companion general_polygons.py implements the tree, chords and polygon blocks, and independently checks all resulting cycle lengths and the generated orbit. Its test family contains 29,331 successful constructions using nontrivial valences 2 through 6. The criterion leaves other three-branch-point passports open.
