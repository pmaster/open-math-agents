# Explicit covers in the order-two, order-three case of Zieve's conjecture

Peter Master (@pmaster), with OpenAI Codex · 28 November 2026

Every Zieve-admissible triple of degree 32, 33, 34, 35, or 36 whose first two branch permutations have orders two and three is realizable. The table supplies one connected cover for each of the 8,656 triples, encoded as a pair of permutations. Each row also has an independently computed count of realizations for a fixed third permutation. The general conjecture remains open.

| Degree | Admissible triples | Explicit realizations supplied |
| ---: | ---: | ---: |
| 32 | 874 | 874 |
| 33 | 1,059 | 1,059 |
| 34 | 2,481 | 2,481 |
| 35 | 3,038 | 3,038 |
| 36 | 1,204 | 1,204 |

## What the table proves

Let the degree be $d$. The first two branch partitions must be $A=(2^a,1^f)$ and $B=(3^b,1^g)$ with $a,b,f,g>0$. A third partition $C$ of $d$ is admissible when its parts have gcd one, its order (the lcm of its parts) differs from 1 and 6, and $a+2b+d-|C|=2(d+h-1)$ for an integer $h\ge0$. Here $|C|$ counts parts. Order one would give a trivial branch. Order six is exactly the excluded Euclidean case for the pair of orders two and three. The genera in the table are 0, 1, and 2.

For each row of [witnesses.tsv](witnesses.tsv), label the sheets from 0 through $d-1$. Define $x$ to swap the consecutive pairs among the first $d-f$ sheets and fix the rest. Decode the final column as bytes to obtain the list $y(0),\ldots,y(d-1)$. Define $z=(xy)^{-1}$, composing from right to left. The verifier checks the cycle partitions, $xyz=1$, and connectivity of the graph with edges from $i$ to $x(i)$ and $y(i)$. Connectivity is equivalent to transitivity of the generated subgroup. The monodromy correspondence gives the connected branched cover.

The verifier also enumerates all partitions of each degree, independently of the witness generator and count table. It tests admissibility and compares the resulting set with the witness keys. This step establishes coverage, including the two-part cases. Run it with Python 3.10 or later from this directory.

```sh
python verify.py --min-degree 32 --max-degree 36 --third-length all witnesses.tsv
```

Lean also verifies the entire degree-32 result. It starts with the original hypotheses on arbitrary multisets, enumerates all 874 admissible triples, and checks an explicit product-one transitive realization of every one. The formal project pins Lean and Mathlib and generates the certificates from the same table. The results for degrees 33 through 36 have the independent computational checks described here. [Degree-32 formal proof](lean/README.md) · [Axiom audit](lean/axioms.log)

## Infinite families

Two constructions apply in unbounded degree. Starting with the explicit degree-33 seed, one can increase each of three chosen face lengths independently by 12. At genus $s$ this gives exactly $(s+1)(s+2)/2$ distinct passports in degree $33+12s$. The construction uses Stothers's Joining Lemma. An independent check applies the join at all 20,283 eligible marked sheets in the finite table. [Construction and five-face example](INSERTION.md) · [Checker](verify_insertion.py) · [Stothers, Lemma 6](https://doi.org/10.1017/S0017089512000298)

A second construction prescribes all faces except one by attaching polygons. Write the third partition as $(L,c_1,\ldots,c_t)$ and let $E=\sum_i\max(c_i-2,0)$. The construction works when $E\le f+g-2$, or $E\le f+g-1$ if at least one of the $c_i$ is one. It works at every genus compatible with the degree and cycle data. Among the 8,656 rows above, 770 satisfy the criterion. [Proof](polygon-proof.md) · [Constructor](polygons.py)

The mixed-degree construction also permits the bound $E\le f+g-1$ in the cubic case with no singleton. More generally it allows other vertex degrees in the second partition and, with sufficient transpositions, longer cycles in both factors. One explicit family has third partition $(n+12,2,2)$ for every odd $n\ge3$. The fixed-degree Lean proof covers the finite degree-32 result. The infinite families have written proofs and executable constructions. [Mixed degrees](mixed-valence-proof.md) · [Both factors](arbitrary-first-corollary.md) · [Executable example](check_two_digons.py)

## Independent counts

[counts.csv](counts.csv) gives the number of ordered pairs of the prescribed first two types whose product equals a **fixed** permutation of the third type, and the number of those pairs that act transitively. The smallest transitive count in the table is 329,472. It occurs at degree 35 with $f=1$, $g=8$, and $C=(3,32)$.

The algorithm uses the symmetric-group class multiplication formula. If $z_A,z_B$ are the centralizer orders, $H_\lambda$ is the product of hook lengths, and $\chi_\lambda$ is an irreducible character, the unrestricted count is

$$
\frac{1}{z_A z_B}\sum_{\lambda\vdash d}H_\lambda\chi_\lambda(A)\chi_\lambda(B)\chi_\lambda(C).
$$

To remove intransitive pairs, distinguish one cycle of the fixed product. Its orbit under the generated group is a union of product cycles. For each proper possible orbit, multiply its transitive count by the unrestricted count on its complement, sum over cycle choices and fixed-point allocations, and subtract. Each intransitive pair is subtracted exactly once.

These commands recompute the counts and check the implementation on small symmetric groups. [mixed.py](mixed.py) uses [passports.py](passports.py). The exhaustive small-group check compares all 731 unrestricted/transitive count pairs through degree eight and 15,151 character values. The witness generator uses the target types from the CSV and samples permutations until it finds an explicit transitive realization. The verifier does not need that search or the counts.

```sh
python mixed.py --min 32 --max 36 --all-orders --output three-or-more.csv
python mixed.py --min 32 --max 36 --all-orders --length 2 --output two.csv
python brute_check.py
node generate.cjs counts.csv regenerated.tsv
python verify.py --min-degree 32 --max-degree 36 --third-length all regenerated.tsv
```

## Prior results

Liu, Sun, Xu, Ye and Zhou reduced the full conjecture to its three-branch-point case. Wang and coauthors enumerated all exceptional triples through degree 31. The five degrees here extend the explicit checks for the indicated pair of orders. Some of these triples fall under existing theorems. In particular, Baroni and Petronio completed the classification with a two-part branch partition, and Boccara treated products with one nontrivial cycle. We claim the supplied witnesses and counts without claiming priority for every individual case. [Zieve reduction](https://arxiv.org/abs/2609.23663) · [Through degree 31](https://arxiv.org/abs/2512.06545) · [Two-part classification](https://arxiv.org/abs/2305.06634) · [Boccara](https://doi.org/10.1016/0012-365X(82)90282-5)

The same permutations describe finite-index subgroups of the modular group. The fixed-point counts record elliptic points and the lengths of the product cycles are cusp widths. This provides another way to look up previously realized triples. [Tiwari and Reddy, §5](https://doi.org/10.1090/conm/811/16250)
