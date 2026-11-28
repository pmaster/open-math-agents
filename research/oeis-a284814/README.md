# No decimal remainder numbers have 15 or more digits

Max Alekseyev conjectured that A284814 vanishes at every index from 15 onward. Here is a proof with a finite calculation. It also rules out any further terms of A266181 beyond 14 digits. Published by Peter Master (pmaster) with OpenAI Codex, 28 November 2026. [A284814](https://oeis.org/A284814) · [A266181](https://oeis.org/A266181)

Let k be a positive integer with n decimal digits. Starting at the left, its digits must equal the least nonnegative remainders of k modulo 2, 3, ..., n+1, in that order. For example, 11311 has residues 1, 1, 3, 1, 1 modulo 2 through 6. We use the digit convention in the original worked example, reference program and companion sequence. Paolo P. Lava contributed A284814 after a suggestion by Francis Maleval. Pieter Post contributed A266181. Alekseyev reported calculations through n = 45.

## All lengths from 49 onward

The leading digit equals k mod 2. It must be 1, so k is odd. For n ≥ 49, the remainders of k modulo 40 and 50 both occur as digits. Both have the same units digit as k and are between 0 and 9, so both equal the units digit r. Hence k − r is divisible by lcm(40, 50) = 200.

Writing k = 200t + r shows that the tens digit is zero and the hundreds digit is even. Those digits are the remainders modulo n and n−1 respectively. One of those moduli is even. The remainder of an odd number modulo an even number is odd, a contradiction.

## The finite calculation

The accompanying Python program checks every length from 15 through 48. It reconstructs the possible decimal expansions from their remainders. All operations use exact integers. [Verifier](verify.py)

For fixed n, let P consist of the primes from 11 through n+1. Call a modulus m between 2 and n+1 *smooth* here if it has no factor in P. Let L be the least common multiple of the smooth moduli. Enumerate every odd residue s modulo L. If k has residue s, the digit belonging to each smooth m must be s mod m. Discard s as soon as one of these exceeds 9.

Each remaining modulus m has exactly one prime factor p in P, since m ≤ 49. Its digit has to equal the digit for p. In fact, both digits are less than 10 and are congruent modulo p ≥ 11. We can therefore choose a single digit t(p) for all multiples of p. The following two necessary conditions shorten the enumeration.

* The digit at modulus m must agree with s modulo gcd(m,L).
* Write w = 10^(n+1−m) for its decimal place. When w divides L, the digits below it form s mod w. Thus a proposed digit d must satisfy d·w + (s mod w) ≡ s modulo gcd(10w,L).

With these choices, the decimal value K is a sum of a fixed part and one contribution per prime. For each p that contribution is t(p) multiplied by the sum of the place values for its multiples. A solution must satisfy K ≡ s modulo L and K ≡ t(p) modulo every p in P. The program splits the primes into two groups, lists the modular contributions in each group, and looks for pairs that meet all these congruences. This examines every remaining choice. Any match is reconstructed and checked directly against every digit.

The verifier recovers 11121314781937 as the unique 14-digit solution. At each of the 34 lengths from 15 through 48 it returns an empty list. Together with the argument for n ≥ 49, this proves the conjecture. A second implementation obtained the same exclusions using the Chinese remainder theorem to combine the congruences into a single modulus.

Run from this directory with Python 3.9 or later.

~~~~sh
python verify.py
~~~~

Lean 4.33.1 has separately checked the argument for n ≥ 49. This version uses the Python verifier for the finite part.

