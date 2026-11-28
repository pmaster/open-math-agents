# Increasing a marked face by twelve

For all $i,j,k\ge0$, put $s=i+j+k$. The following passport of degree $33+12s$ is realized by a transitive permutation triple of genus $s$:

$$
 \big(2^{16+6s}1,\quad 3^{10+4s}1^3,\quad
       (4,5,6+12i,7+12j,11+12k)\big).
$$

The three partitions each have gcd one. The last contains 4 and 5, so the order of the third permutation is divisible by 20 and the orbifold condition in Zieve's conjecture holds. At each fixed $s$ this gives exactly $\binom{s+2}{2}$ distinct passports in the displayed family. The three adjustable lengths are distinguished by their residues modulo 12.

## The insertion

Compose permutations from right to left. A transitive pair $A,B$ gives the identity-product triple $A,B,(AB)^{-1}$. Its faces are the cycles of $AB$, which have the same lengths as those of the inverse. Suppose $A$ has order two, $B$ has order three, and $B(v)=v$ on a face of length $L$.

Use the following permutations on $\{0,\ldots,12\}$:

$$
\begin{aligned}
A_0&=(1\,2)(3\,12)(4\,7)(5\,9)(6\,10)(8\,11),\\
B_0&=(0\,2\,12)(3\,7\,11)(4\,9\,6)(5\,10\,8).
\end{aligned}
$$

Here $A_0$ fixes 0, $B_0$ fixes 1, and direct multiplication gives $A_0B_0=(0\,1\,\cdots\,12)$. Identify 0 with $v$ and use twelve fresh labels for $1,\ldots,12$. Extend $A$ by the six new transpositions of $A_0$. Replace the $B$-fixed point $v$ by the action of $B_0$ on the thirteen labels. Write $A',B'$ for the resulting permutations.

All original arrows of $AB$ from darts other than $v$ persist, since $B^{-1}(v)=v$. For labels $j=0,\ldots,11$, the gadget has $A_0B_0(j)=j+1\ne0$, so $B_0(j)\ne0$ and $A'B'(j)=j+1$. Finally $B_0(12)=0$, hence $A'B'(12)=A(v)=AB(v)$. The old arrow $v\longmapsto AB(v)$ is therefore replaced by

$$
 v\longmapsto1\longmapsto2\longmapsto\cdots\longmapsto12\longmapsto AB(v).
$$

The selected face gains twelve darts and all other faces persist. The old generator graph remains connected on its old vertices because only a fixed-point loop was removed. Every new vertex is in the orbit of $v$ by the displayed path. The counts of fixed points of both generators stay constant, and they gain six transpositions and four 3-cycles, respectively. In the Euler formula
$$
 2-2g=\#\mathrm{cycles}(A)+\#\mathrm{cycles}(B)+\#\mathrm{cycles}(AB)-d
$$
the right side changes by $6+4-12=-2$, so the genus increases by one. Label 1 supplies a new $B$-fixed mark on the same face. Marks on other faces remain usable independently.

This is an application of Stothers's Joining Lemma. Delete the old $B$-fixed leaf $v$ and leave its former $A$-partner $u=A(v)$ fixed. The remaining diagram is connected and its selected face is shortened to $L-1$. Stothers's join replaces the two $A$-fixed points $u$ and 0 of the two diagrams by the transposition $(u\,0)$. It merges the two faces of lengths $L-1$ and 13. Upon identifying 0 with the deleted label $v$, this gives exactly the permutation construction above. [W. Wilson Stothers, *Subgroups of finite index in $(2,3,n)$-triangle groups*, §3, Definition 5 and Lemma 6](https://doi.org/10.1017/S0017089512000298)

## The five-face seed

Number the darts $0,\ldots,32$. Let $A=(0\,1)(2\,3)\cdots(30\,31)$. Take

$$
\begin{aligned}
 B={}&(0\,31\,3)(2\,22\,27)(4\,28\,17)(5\,9\,14)(7\,18\,20)\\
    & (8\,19\,23)(11\,25\,32)(12\,15\,24)(13\,30\,29)(16\,26\,21).
\end{aligned}
$$

Its fixed darts are $6,1,10$. The $AB$ cycles through them, in that order, are

$$
(6\,7\,19\,22\,26\,20),\quad
(1\,0\,30\,28\,16\,27\,3),\quad
(10\,11\,24\,13\,31\,2\,23\,9\,15\,25\,32).
$$

The remaining faces are $(4\,29\,12\,14)$ and $(5\,8\,18\,21\,17)$. The four $A$-pairs $(18,19)$, $(16,17)$, $(2,3)$, and $(12,13)$ connect all five cycles in the order $6,5,7,11,4$ of face lengths. Thus the seed is transitive. Euler's formula gives genus zero. Apply the insertion $i,j,k$ times starting at darts $6,1,10$ respectively, updating only the mark used in each step. This proves the displayed family.

## Marks on the finite witnesses

Let $H$ be the gcd of the face lengths other than the one selected, with one occurrence of $L$ removed. In this dataset at least one face remains. The third gcd after $n$ insertions is $\gcd(H,L+12n)$. Given the seed condition $\gcd(H,L)=1$, all $n\ge0$ give gcd one exactly when every prime divisor of $H$ divides 12. For a prime $p\mid H$ with $p\nmid12$, the congruence $L+12n=0\bmod p$ has solutions. In every case $n=Ht$ gives gcd one for all $t\ge0$. For $n>0$, the enlarged face has length greater than 6, so the third permutation cannot have order 6.

Each entry in the marked-length column counts a pair consisting of a seed passport and a distinct marked length in its supplied witness. A face with several fixed darts is counted once in the face column, and two marked faces of the same length in one witness contribute one marked length. Other realizations of a passport may supply further marks.

| Degree | Passports | $B$-fixed darts | Marked faces | Marked lengths | Lengths admissible at every step | Passports with such a length |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 874 | 1,964 | 1,441 | 1,391 | 1,338 | 858 |
| 33 | 1,059 | 3,447 | 2,142 | 2,031 | 1,965 | 1,041 |
| 34 | 2,481 | 3,567 | 2,914 | 2,869 | 2,801 | 2,442 |
| 35 | 3,038 | 7,459 | 5,308 | 5,069 | 5,028 | 3,030 |
| 36 | 1,204 | 3,846 | 2,496 | 2,375 | 2,314 | 1,188 |
| **Total** | **8,656** | **20,283** | **14,301** | **13,735** | **13,446** | **8,559** |

For each of these five degrees $d$, the marked lengths occurring anywhere in the supplied witnesses are exactly $4,\ldots,d-1$.

Run the following command with the combined witness table to regenerate the per-passport data. Each marked face is recorded with its length and every $B$-fixed dart that lies on it. The verifier constructs and checks the complete enlarged permutations for every fixed dart, checks the gadget, and exercises all 64 parameter triples with $0\le i,j,k\le3$.

```sh
python verify_insertion.py witnesses.tsv --markers marks.tsv
```

## Relation to earlier constructions

Stothers gives the joining operation and its exact effect on cusp widths. Jones traces the development of joining coset diagrams and explains related connected sums of dessins. Tiwari and Reddy distinguish existence for a given short signature from the more detailed problem that prescribes every cusp width. Searches for the degree-33 cusp split $(4,5,6,7,11)$, including its elliptic counts and the three independently varying lengths, did not identify a publication stating this particular family. The example above supplies its own seed and verification. [Stothers, §3](https://doi.org/10.1017/S0017089512000298) · [Gareth A. Jones, *Joining dessins together*](https://arxiv.org/abs/1810.03960) · [Devendra Tiwari and Harshavardhan Reddy, *Revisiting Kulkarni’s topological proof of Millington’s theorem*, §5](https://doi.org/10.1090/conm/811/16250)
