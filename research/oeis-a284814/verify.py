"""Verify the finite part of the A284814 conjecture with exact integers.

Run with Python 3.9 or later. The output lists all witnesses for each length.
Indices m run from 2 to n+1, in decimal order from left to right.
"""

from itertools import product
from math import gcd, isqrt, lcm


def prime(value):
    return value >= 2 and all(value % j for j in range(2, isqrt(value) + 1))


def satisfies_digits(k):
    return all(k % m == int(d) for m, d in enumerate(str(k), 2))


def subset_sums(domains, groups, moduli):
    """Yield a vector of modular sums and the ordinary decimal contribution."""
    for digits in product(*(domains[p] for p, _ in groups)):
        amount = sum(d * c for d, (_, c) in zip(digits, groups))
        assigned = {p: d for d, (p, _) in zip(digits, groups)}
        yield tuple((amount - assigned.get(m, 0)) % m for m in moduli), amount


def witnesses(n):
    if not 9 <= n <= 48:
        raise ValueError("This verifier is for lengths 9 through 48.")
    indices = range(2, n + 2)
    place = {m: 10 ** (n + 1 - m) for m in indices}
    primes = [p for p in indices if p > 7 and prime(p)]
    groups = {p: [m for m in indices if m % p == 0] for p in primes}
    smooth = [m for m in indices if all(m % p for p in primes)]
    L = lcm(*smooth)
    moduli = [L, *primes]
    weights = {p: sum(place[m] for m in groups[p]) for p in primes}

    for s in range(1, L, 2):
        known = {m: s % m for m in smooth}
        if any(value > 9 for value in known.values()):
            continue

        def possible(m, digit):
            # Low decimal places already fixed by s must agree with this digit.
            w = place[m]
            if L % w:
                return True
            return (digit*w + s % w - s) % gcd(L, 10*w) == 0

        if any(not possible(m, d) for m, d in known.items()):
            continue
        domains = {}
        for p in primes:
            domains[p] = [
                d for d in range(10)
                if all((s - d) % gcd(L, m) == 0 and possible(m, d)
                       for m in groups[p])
            ]
        if any(not values for values in domains.values()):
            continue

        fixed = sum(d * place[m] for m, d in known.items())
        targets = tuple(((s if m == L else 0) - fixed) % m for m in moduli)
        halves = [[], []]
        sizes = [1, 1]
        for p in sorted(primes, key=lambda p: len(domains[p]), reverse=True):
            side = int(sizes[1] < sizes[0])
            halves[side].append((p, weights[p]))
            sizes[side] *= len(domains[p])
        lookup = {}
        for vector, amount in subset_sums(domains, halves[0], moduli):
            lookup.setdefault(vector, []).append(amount)
        for vector, right in subset_sums(domains, halves[1], moduli):
            complement = tuple((t - v) % m for t, v, m in zip(targets, vector, moduli))
            for left in lookup.get(complement, ()):
                k = fixed + left + right
                if len(str(k)) != n or not satisfies_digits(k):
                    raise ArithmeticError("Unexpected reconstruction")
                yield k


if __name__ == "__main__":
    # The last previously known solution is a positive control for the search.
    if sorted(witnesses(14)) != [11121314781937]:
        raise ArithmeticError("Positive control failed")
    for n in range(15, 49):
        found = sorted(witnesses(n))
        print(n, found, flush=True)
        if found:
            raise ArithmeticError("Counterexample found")

