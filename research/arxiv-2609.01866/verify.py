from collections import Counter
from fractions import Fraction
from itertools import product

G = tuple(product(range(4), range(3)))
e = (0, 0)

def add(g, h):
    return g[0] ^ h[0], (g[1] + h[1]) % 3

def translated(g, coset):
    return frozenset(add(g, h) for h in coset)

def cosets(subgroup):
    return sorted({translated(g, subgroup) for g in G}, key=sorted)

def action(components):
    permutations = {g: [] for g in G}
    for subgroup, count in components:
        orbit = cosets(subgroup)
        for _ in range(count):
            for g in G:
                perm = permutations[g]
                offset = len(perm)
                perm.extend(offset + orbit.index(translated(g, X)) for X in orbit)
    return permutations

def cycles(perm):
    seen = set()
    total = 0
    for i in range(len(perm)):
        if i in seen:
            continue
        total += 1
        while i not in seen:
            seen.add(i)
            i = perm[i]
    return total

def check():
    T = {e}
    Z = {g for g in G if g[0] == 0}
    V = {g for g in G if g[1] == 0}
    BZ = {g for g in G if g[0] in {0, 2}}
    CZ = {g for g in G if g[0] in {0, 3}}
    subgroup_list = []
    for mask in range(1, 1 << len(G), 2):
        H = {g for i, g in enumerate(G) if (mask >> i) & 1}
        if all(add(g, h) in H for g in H for h in H):
            subgroup_list.append(H)
    assert len(subgroup_list) == 10
    X = action([(T, 1), (BZ, 8), (CZ, 8), (set(G), 4)])
    Y = action([(Z, 5), (V, 4), (BZ, 4), (CZ, 4)])
    weighted, ordinary = [], []
    for label, P in [('X', X), ('Y', Y)]:
        assert all(sorted(p) == list(range(48)) for p in P.values())
        assert len(set(map(tuple, P.values()))) == 12
        assert all([P[g][i] for i in P[h]] == P[add(g, h)] for g in G for h in G)
        degrees = {g: cycles(P[g]) for g in G}
        print(label, 'cycle numbers', sorted(degrees.items()))
        F, O = Counter(), Counter()
        for H in subgroup_list:
            for g in H:
                F[degrees[g]] += Fraction(1, len(H))
        for g in G:
            O[degrees[g]] += Fraction(1, len(G))
        weighted.append(F)
        ordinary.append(O)
    assert weighted[0] == weighted[1]
    diff = {j: ordinary[0][j] - ordinary[1][j] for j in ordinary[0] | ordinary[1]}
    assert {j: v for j, v in diff.items() if v} == {26: Fraction(-1, 4), 30: Fraction(1, 4)}
    print('F', sorted(weighted[0].items()), 'ordinary difference', sorted(diff.items()))

if __name__ == '__main__':
    check()
