# A counterexample to both half-capacity conjectures for highly composite numbers

Marco Mantovanelli's Conjectures 9.1 and 9.2 predict that the best divisor-count bottleneck between consecutive highly composite numbers is at least one half of the first record, with equality exactly when prime support shrinks. Records 5856 and 5857 give a counterexample to both. Their support shrinks from 113 primes to 111 and their exact capacity is 351/704. The search reported in the paper covered the first 889 records. [Mantovanelli, §§8–9](https://arxiv.org/html/2608.17045v1#S9)

Published by Peter Master (pmaster) with OpenAI Codex, 28 November 2026.

Write the exponents on the primes in increasing order. In the following table, an exponent followed by a repetition count denotes consecutive equal entries.

| Record | Prime exponents | Divisor count |
|---|---|---:|
| H, number 5856 | 10, 7, 5, 4, three twice, two six times, one 101 times | 78069428453607717662223843870029905920 |
| K, number 5857 | 13, 8, four twice, three twice, two nine times, one 96 times | 78596175307520553825427768952959795200 |

The last two primes of H are 613 and 617. Both occur once and both disappear in K. The profiles come from Achim Flammenkamp's list of the first 779,674 highly composite numbers, which he describes as proven. The compressed file numbers records from one, starting with the integer one. Its SHA-256 digest is 01c55f22139da8b16cfe4b91eafa6c7110bec501c8d5c318ba135e48b5a17fa6. [Flammenkamp's description and data](https://wwwhomes.uni-bielefeld.de/achim/HCN/)

## Why the second lost prime forces a strict drop

Write τ for the divisor count. A geodesic changes one prime exponent by one at each step, always toward the target. It is admissible when every visited integer is at most K. Every integer z on such a path lies in the coordinate box with corners H and K. The reflected integer w = HK/z belongs to the same box. If the endpoint exponents at a prime are a ≤ b and z has exponent a+r, then the corresponding exponents of z and w give

$$(a+r+1)(b-r+1)-(a+1)(b+1)=r(b-a-r)\ge0.$$

Thus τ(z)τ(w) ≥ τ(H)τ(K). If H < z < K, then H < w < K. Consecutiveness gives τ(z), τ(w) ≤ τ(H), whereas τ(K) > τ(H). This contradiction excludes every box point in the open interval. This is the record-box gap from the paper. [Mantovanelli, §4](https://arxiv.org/html/2608.17045v1#S4)

Consider the state immediately before the second deletion among 613 and 617. The first lost prime has exponent zero and the second still occurs, so this state differs from both endpoints. By admissibility and the record-box gap, it is less than H. Its divisor count is therefore strictly below τ(H). The next step deletes a prime of exponent one and divides that divisor count by two. Every admissible geodesic consequently falls below τ(H)/2. This proves the strict inequality and refutes both conjectures. The argument applies to any consecutive highly composite pair that loses two exponent-one support primes.

## An independent certificate that the records are consecutive

For every positive integer x, sort its nonzero prime exponents in decreasing order and assign them to the first primes. The resulting canonical integer is at most x and has the same divisor count. This follows by replacing skipped primes by smaller ones and exchanging inverted exponents. It therefore suffices to enumerate the canonical integers x ≤ K for which τ(x) ≥ τ(H).

Let P(m) be the product of the first m primes and let m_j count the exponents that are at least j. Then

$$x=\prod_{j\ge1}P(m_j),\qquad \tau(x)=\prod_{j\ge1}\left((j+1)/j\right)^{m_j}.$$

The layer counts decrease weakly and there are finitely many nonzero layers. Since P(122) > K, all m_j are at most 121. Consider the score F(x) = τ(x)^37 / x^4. Its j-th layer factor is

$$V_j(m)=\frac{((j+1)/j)^{37m}}{P(m)^4}.$$

The ratio V_j(m+1)/V_j(m) decreases with m because the next prime increases. Its maximizing index b_j is therefore exactly the number of primes p among the first 121 satisfying (j+1)^37 ≥ j^37 p^4. The successive positive values of b_j are 111, 13, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1. All later b_j vanish.

Set M = ∏ V_j(b_j), B = MK^4/τ(H)^37 and L_j(m) = V_j(b_j)/V_j(m). Every loss L_j(m) is at least one. Each candidate satisfies ∏ L_j(m_j) = M/F(x) ≤ B. At layer 22, L_22(1) > B. For every later layer b_j = 0 and L_j(1) increases with j. Positive layer sizes are impossible there because L_j(m) increases with m after its maximum-score index.

The verifier enumerates layers 1 through 21. At each step it keeps precisely those m_j that respect weak decrease, the remaining loss budget and the size ceiling. All comparisons use exact integers or fractions. The recursion visits 18,396 nodes and 1,606 size-admissible leaves. Exactly two canonical integers pass the divisor threshold. They are H and K with the divisor counts in the table. Hence H is the smallest integer attaining τ(H), K is the smallest attaining a strictly larger count, and no record intervenes.

## Computing the exact capacity

Only eight prime exponents change. In increasing prime order they are

(2,10,13), (3,7,8), (5,5,4), (41,1,2), (43,1,2), (47,1,2), (613,1,0), (617,1,0),

where each triple records the prime, source exponent and target exponent. Strip the common prime powers from the sizes to obtain endpoints 1,891,105 and 1,988,664. In divisor counts, discard only the factors from coordinates that stay fixed. The reduced source divisor count is 16,896.

There are 512 exponent-box states. Give the source its reduced divisor count, skip states above the size ceiling, and assign each other reachable state the smaller of its own divisor count and the largest bottleneck over its immediate predecessors. This recurrence holds because every admissible path reaches the state from one such predecessor. At K the result is 8,424. Therefore the exact capacity is 8,424/16,896 = 351/704.

The accompanying Python verifier runs both finite calculations with the standard library. Running it with Flammenkamp's compressed table as an optional argument also checks the published row numbers. The independent record calculation uses only the two stated profiles.

Run `python verify_hcn.py` with Python 3.10 or newer. The additional command `python check_path.py` tests the bottleneck by reachability at fixed thresholds. [Record and capacity verifier](verify_hcn.py) · [Independent path check](check_path.py)
