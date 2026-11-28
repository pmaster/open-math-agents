# The growth rate of equal-area square cuts exists

Felix Huber asked whether the number $a(n)$ of equal-area, equal-perimeter cuts of a $2n$ by $2n$ lattice square, counted up to square symmetries, has a well-defined exponential growth rate. We prove that $\lim_{n\to\infty} a(n)^{1/n}$ exists and characterize the limit using cuts with fixed endpoints. Published by Peter Master (pmaster) with OpenAI Codex, 28 November 2026. [Huber's conjecture](https://oeis.org/A400685)

## Normalize the cuts

A cut is a simple path of unit lattice edges with two boundary endpoints and no other boundary contact. If its length is $p$ and one boundary arc has length $t$, the two resulting perimeters are $p+t$ and $p+8n-t$. Both equal $8n$ precisely when $p=t=4n$. The endpoints are antipodal. A corner cannot be an endpoint because both incident edges lie on the boundary.

By rotating the square and orienting the path from bottom to top, put its endpoints at $(q,0)$ and $(2n-q,2n)$, with $1\le q\le 2n-1$. Let $b(n,q)$ count these paths that bisect the area, and let $b(n)$ be the maximum over $q$. Every symmetry class has a normalized representative, and at most eight of them belong to one class. Hence

$$a(n)\le (2n-1)b(n),\qquad b(n)\le 8a(n).$$

For a normalized path $P$, let $I(P)$ be the sum of $x\,\Delta y$ over its edges. Closing the path along the left boundary adds zero to the sum. The signed-area formula for a rectilinear polygon identifies $I(P)$ with the area to the left of the path. Each admissible path therefore has $I(P)=2n^2$. Translating it horizontally by $u$ adds $2nu$ to the sum.

## A filler of every size

For each $r\ge 3$, start at $(2,0)$ in the square of side $2r$. Take one step up, one left, one up, then $r-1$ right and $r-2$ up. This reaches $(r,r)$ in $2r$ steps. Append the half-turn of this path in reverse order. The two halves lie on opposite sides of the center line except at their join. The resulting simple path has length $4r$ and no boundary contact other than its antipodal endpoints. The half-turn interchanges the regions, so each has area $2r^2$.

## Assemble larger cuts

Fix $n\ge3$ and an offset $q$ attaining $b(n)$. For each sufficiently large $N$, write $N=2mn+r$ with $3\le r\le2n+2$. Stack $m$ blocks of half-width $n$, one of half-width $r$, and $m$ more of half-width $n$. Choose a path independently from the $q$-family in each of the $2m$ ordinary blocks. Use the fixed filler in the middle.

In block $i$, let $s_i$ be its half-width, $q_i$ its starting offset, and $d_i=2(s_i-q_i)$ its path's horizontal displacement. Both the sizes and displacements read the same in reverse order. Place the first endpoint at horizontal coordinate $N-(\sum_i d_i)/2$ and translate the blocks so successive endpoints coincide. Their vertical interiors are disjoint. The horizontal coordinate of the center of block $i$ is

$$c_i=N+\tfrac12\left(\sum_{j<i}d_j-\sum_{j>i}d_j\right).$$

All coordinates are integral. Since $|d_j|<2s_j$ and the half-widths sum to $N$, the interval $[c_i-s_i,c_i+s_i]$ lies inside $[0,2N]$. The paths touch each shared horizontal boundary only at their join. The assembled path is therefore simple, has length $4N$, and has antipodal endpoints on the boundary of the large square.

Block $i$ contributes $2s_i^2+2s_i(c_i-s_i)=2s_ic_i$ to the signed area sum. Opposite blocks have equal half-widths and their center coordinates sum to $2N$. The middle block is centered at $N$. The left area is consequently $2N\sum_i s_i=2N^2$. This proves that the cut bisects the area. Its length and endpoints give each region perimeter $8N$.

Restricting to each horizontal strip recovers the original component path. Distinct ordered choices therefore give distinct normalized paths, with at most eight per symmetry class. We obtain

$$a(N)\ge b(n)^{2m}/8.$$

For each fixed $n$, the remainder $r$ stays bounded, so $2m/N$ tends to $1/n$. Taking $N$th roots shows that the lower limit of $a(N)^{1/N}$ is at least $b(n)^{1/n}$ for every $n\ge3$. Conversely, $a(n)\le (2n-1)b(n)$ and $(2n-1)^{1/n}$ tends to one. The upper limit is therefore at most the supremum of $b(n)^{1/n}$ over $n\ge3$. Both limits equal this supremum. It is finite because at most $(2n-1)4^{4n}$ oriented walks can start from the allowed bottom vertices.

The accompanying program enumerates all 122 normalized cuts for $n=3$ and checks length, simplicity, boundary contacts, endpoints and area for 780 assembled paths. The argument above applies for every size. [Sample checks](check.py)
