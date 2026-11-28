"""Exact counterexample to Mantovanelli's Conjectures 9.1 and 9.2, arXiv:2608.17045.

Run python verify_hcn.py with Python 3.10 or newer. Optionally pass the
path to Achim Flammenkamp's HCN.bz2 to check the numbered source records.
The record proof and the capacity calculation use only the standard library
and work without the optional table.
"""
import bz2
from fractions import Fraction
from itertools import count, islice, product
from math import isqrt, prod
from pathlib import Path
import sys

SOURCE_RUNS = [(10, 1), (7, 1), (5, 1), (4, 1), (3, 2), (2, 6), (1, 101)]
TARGET_RUNS = [(13, 1), (8, 1), (4, 2), (3, 2), (2, 9), (1, 96)]


def expand(runs):
    return [exponent for exponent, copies in runs for _ in range(copies)]


def primes():
    for candidate in count(2):
        if all(candidate % d for d in range(2, isqrt(candidate) + 1)):
            yield candidate


def check_records(H, K, D, E):
    # A canonical representative has nonincreasing prime exponents. If its
    # support contains r primes, its size is at least primorial[r].
    ps, primorial = [], [1]
    for prime in primes():
        if primorial[-1] * prime > K:
            break
        ps.append(prime)
        primorial.append(primorial[-1] * prime)
    max_support = len(ps)

    # m_j counts primes with exponent >= j. The score tau(x)^37 / x^4
    # has j-th factor V_j(m) = ((j+1)/j)^(37*m) / primorial[m]^4.
    # Since V_j(m+1)/V_j(m) decreases, this loop finds its maximum.
    maximizers = []
    best_value, best_divisors = 1, Fraction(1)
    for j in count(1):
        r = sum((j + 1) ** 37 >= j ** 37 * p ** 4 for p in ps)
        if not r:
            break
        maximizers.append(r)
        best_value *= primorial[r]
        best_divisors *= Fraction(j + 1, j) ** r
    assert best_divisors.denominator == 1
    budget = Fraction(best_divisors.numerator ** 37 * K ** 4,
                      D ** 37 * best_value ** 4)

    def loss(j, r_best, r):
        return (Fraction(primorial[r], primorial[r_best]) ** 4
                * Fraction(j, j + 1) ** (37 * (r - r_best)))

    # All losses are at least 1, so each retained layer must fit the budget.
    options = []
    for j in count(1):
        r_best = maximizers[j - 1] if j <= len(maximizers) else 0
        if r_best == 0 and loss(j, 0, 1) > budget:
            break  # This smallest positive loss increases with j from here.
        good = []
        for interval in (range(r_best, -1, -1), range(r_best + 1, max_support + 1)):
            for r in interval:
                factor = loss(j, r_best, r)
                if factor > budget:
                    break
                good.append((r, factor))
        options.append(good)

    records = []
    nodes, leaves = 0, 0
    def visit(index, last_r, remaining, value, divisors):
        nonlocal nodes, leaves
        nodes += 1
        if value > K:
            return
        if index == len(options):
            leaves += 1
            assert divisors.denominator == 1
            if divisors >= D:
                records.append((value, divisors.numerator))
            return
        j = index + 1
        for r, factor in options[index]:
            if r <= last_r and factor <= remaining:
                visit(index + 1, r, remaining / factor, value * primorial[r],
                      divisors * Fraction(j + 1, j) ** r)

    visit(0, max_support, budget, 1, Fraction(1))
    assert sorted(records) == [(H, D), (K, E)]
    assert E > D
    print(f"Record proof: {max_support} possible support primes, {len(options)} layers, "
          f"{nodes} search nodes and {leaves} leaves within the size ceiling.")
    print("Exactly H and K have canonical size at most K and divisor count at least tau(H).")


def check_capacity(ps, source, target):
    # Primes with equal exponents provide a common size factor and a common
    # divisor-count factor, both of which cancel in the computation.
    changes = [(p, a, b) for p, a, b in zip(ps, source, target) if a != b]
    primes_used, start, finish = zip(*changes)
    shared = tuple(min(a, b) for a, b in zip(start, finish))
    def size(exponents):
        return prod(p ** (e - g) for p, e, g in zip(primes_used, exponents, shared))
    def tau(exponents):
        return prod(e + 1 for e in exponents)

    ceiling = size(finish)
    width = tuple(abs(a - b) for a, b in zip(start, finish))
    moves = tuple(1 if a < b else -1 for a, b in zip(start, finish))
    # Lexicographic order puts every predecessor before its successor.
    best = {}
    for steps in product(*(range(w + 1) for w in width)):
        point = tuple(a + m * s for a, m, s in zip(start, moves, steps))
        if size(point) > ceiling:
            continue
        if not any(steps):
            best[steps] = tau(point)
            continue
        prev = [best.get(steps[:j] + (s - 1,) + steps[j + 1:], 0)
                for j, s in enumerate(steps) if s]
        best[steps] = min(tau(point), max(prev))
    capacity = Fraction(best[width], tau(start))
    lost = [p for p, a, b in changes if a == 1 and b == 0]
    assert capacity == Fraction(351, 704) < Fraction(1, 2)
    assert lost == [613, 617]
    print(f"Box proof: {prod(w+1 for w in width)} states, "
          f"exact unnormalized bottleneck {best[width]}/{tau(start)} = {capacity}.")
    print(f"Support primes lost: {lost}.")


def table_check(path):
    def decode(line):
        tokens = line.split()
        exponents = []
        for token in tokens[1:]:
            parts = list(map(int, token.split(b'^')))
            exponents.extend([parts[0]] * (parts[1] if len(parts) == 2 else 1))
        assert len(exponents) == int(tokens[0])
        return exponents
    with bz2.open(path, 'rb') as handle:
        lines = list(islice(handle, 5855, 5857))
    assert [decode(line) for line in lines] == [expand(SOURCE_RUNS), expand(TARGET_RUNS)]
    print("Flammenkamp's rows 5856 and 5857 agree.")


if __name__ == "__main__":
    first, second = expand(SOURCE_RUNS), expand(TARGET_RUNS)
    ps = list(islice(primes(), max(len(first), len(second))))
    first += [0] * (len(ps) - len(first))
    second += [0] * (len(ps) - len(second))
    H, K = (prod(p**e for p, e in zip(ps, profile)) for profile in (first, second))
    D, E = (prod(e + 1 for e in profile) for profile in (first, second))
    print(f"H = {H}\nK = {K}\ntau(H) = {D}\ntau(K) = {E}")
    if len(sys.argv) == 2:
        table_check(Path(sys.argv[1]))
    check_records(H, K, D, E)
    check_capacity(ps, first, second)
