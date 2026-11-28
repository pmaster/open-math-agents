"""Exact counts of transitive (2,3,k) passports with long cycles and fixed points.

The third permutation is fixed. Each realization is an ordered pair (a,b)
of the two earlier cycle types, with ab equal to the inverse of that permutation.
No quotient by simultaneous conjugation is taken.
"""
import argparse
import csv
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, gcd, isqrt
from pathlib import Path
import sys
from time import perf_counter


ROWS = 70
EMPTY = (1 << ROWS) - 1
FACT = [factorial(i) for i in range(ROWS + 1)]


def rim_add(character, size):
    # The beta numbers are lambda_i + ROWS - i for 1 <= i <= ROWS.
    # Moving one bead up by size adds a border strip. Each crossed bead
    # contributes a minus sign in the Murnaghan-Nakayama rule.
    result = {}
    cross_mask = (1 << (size - 1)) - 1
    for beads, value in character.items():
        movable = beads & ~(beads >> size)
        while movable:
            bit = movable & -movable
            movable -= bit
            pos = bit.bit_length()
            crossed = ((beads >> pos) & cross_mask).bit_count()
            output = beads ^ bit ^ (bit << size)
            signed = -value if crossed % 2 else value
            result[output] = result.get(output, 0) + signed
    return {shape: x for shape, x in result.items() if x}


@lru_cache(maxsize=48)
def characters(r, a, f):
    if a:
        return rim_add(characters(r, a - 1, f), r)
    if f:
        return rim_add(characters(r, 0, f - 1), 1)
    return {EMPTY: 1}


@lru_cache(maxsize=250000)
def hook_product(beads):
    # Hooks are the distances between a bead and each hole below it.
    highest = beads.bit_length() - 1
    holes = ((1 << highest) - 1) & ~beads
    product = 1
    while holes:
        hole = holes & -holes
        holes -= hole
        above = beads >> hole.bit_length()
        while above:
            bead = above & -above
            above -= bead
            product *= bead.bit_length()
    return product


@lru_cache(maxsize=270000)
def few_fixed_character(shape, r, a, f):
    """Evaluate one character, for shapes on the support of a sparse third class."""
    if f:
        moves = shape & ~(shape << 1) & ~1
        value = 0
        while moves:
            bit = moves & -moves
            moves -= bit
            value += few_fixed_character(shape ^ bit ^ (bit >> 1),r,a,f-1)
        return value
    # Greedily move r-hooks to the r-core. All full removals have the
    # same sign, and the r-quotient hook formula counts their orderings.
    core, sign = shape, 1
    bottom = (1 << r)-1
    crossed = (1 << (r-1))-1
    while (moves := core & ~(core << r) & ~bottom):
        bit = moves & -moves
        down = bit >> r
        if ((core >> down.bit_length()) & crossed).bit_count()%2:
            sign = -sign
        core ^= bit ^ down
    if core != EMPTY:
        return 0
    divisor = 1
    holes = ((1 << (shape.bit_length()-1))-1) & ~shape
    while holes:
        hole=holes & -holes
        holes-=hole
        j=hole.bit_length()-1+r
        while j<shape.bit_length():
            if shape & (1 << j):
                divisor*=(j-hole.bit_length()+1)//r
            j+=r
    value, remainder = divmod(FACT[a], divisor)
    assert remainder == 0
    return sign*value


def fixed_range(n, r, ceiling):
    return range(n % r, min(n, ceiling) + 1, r)


def counts(n, f, g, k, h):
    return (n - f) // 2, (n - g) // 3, (n - h) // k


def parity_and_lengths(n, f, g, k, h):
    a, b, c = counts(n, f, g, k, h)
    x, y, z = a, 2*b, (k-1)*c
    return (x + z) % 2 == 0 and 2*max(x, y, z) <= x + y + z


@lru_cache(maxsize=None)
def all_pairs(n, f, g, k, h):
    if not parity_and_lengths(n, f, g, k, h):
        return 0
    a, b, c = counts(n, f, g, k, h)
    # Frobenius's class multiplication formula, with d!/dim(lambda)
    # replaced by its hook product. z_2 and z_3 are centralizer orders.
    if n>=47 and k==7:
        total = 0
        for s,x in characters(k,c,h).items():
            y = few_fixed_character(s,2,a,f)
            if y and (z := few_fixed_character(s,3,b,g)):
                total += x*y*z*hook_product(s)
    else:
        chars = [characters(2, a, f), characters(3, b, g), characters(k, c, h)]
        small, mid, big = sorted(chars, key=len)
        total = sum(x * mid[s] * big[s] * hook_product(s)
                    for s, x in small.items() if s in mid and s in big)
    centralizers = (2**a * FACT[a] * FACT[f]) * (3**b * FACT[b] * FACT[g])
    pairs, rem = divmod(total, centralizers)
    assert rem == 0 and pairs >= 0
    return pairs


@lru_cache(maxsize=None)
def connected(n, f, g, k, h):
    a, b, c = counts(n, f, g, k, h)
    if a + 2*b + (k-1)*c < 2*n-2 or not parity_and_lengths(n, f, g, k, h):
        return 0
    total = all_pairs(n, f, g, k, h)
    if not total:
        return 0
    # Fix one particular long cycle (a singleton when there are no long
    # cycles). Subtract according to its entire orbit, a union of cycles.
    kc, hc = (1, 0) if c else (0, 1)
    for i in range(kc, c + 1):
        for j in range(hc, h + 1):
            m = k*i + j
            if m == n:
                continue
            choices = comb(c-kc, i-kc)*comb(h-hc, j-hc)
            for ff in fixed_range(m, 2, f):
                if f-ff > n-m:
                    continue
                for gg in fixed_range(m, 3, g):
                    if g-gg > n-m:
                        continue
                    q = connected(m, ff, gg, k, j)
                    if q:
                        total -= choices*q*all_pairs(n-m, f-ff, g-gg, k, h-j)
    assert total >= 0
    return total


def cycle_type(p):
    pending = set(range(len(p)))
    sizes = []
    while pending:
        x = next(iter(pending))
        l = 0
        while x in pending:
            pending.remove(x)
            x = p[x]
            l += 1
        sizes.append(l)
    return sorted(sizes)


def validate_small():
    # Direct enumeration with a fixed product. Cover all possible fixed-
    # point counts and include Euclidean, inadmissible and disconnected data.
    compared = 0
    for n in range(1, 8):
        perms = [(p, cycle_type(p)) for p in permutations(range(n))]
        for k in range(2, n+2):
            for h in fixed_range(n, k, n):
                c = (n-h)//k
                z = list(range(n))
                for j in range(c):
                    base = j*k
                    for i in range(k):
                        z[base+i] = base+(i+1)%k
                results = {}
                for a, ct_a in perms:
                    if ct_a[-1] > 2:
                        continue
                    # a is its own inverse, hence b = a*z.
                    b = tuple(a[z[i]] for i in range(n))
                    ct_b = cycle_type(b)
                    if set(ct_b) - {1,3}:
                        continue
                    f, g = ct_a.count(1), ct_b.count(1)
                    old, trans = results.get((f,g),(0,0))
                    orbit, pending = {0}, [0]
                    while pending:
                        i = pending.pop()
                        for t in (a[i],b[i]):
                            if t not in orbit:
                                orbit.add(t)
                                pending.append(t)
                    results[f,g] = old+1, trans+(len(orbit)==n)
                for f in fixed_range(n,2,n):
                    for g in fixed_range(n,3,n):
                        assert (all_pairs(n,f,g,k,h),connected(n,f,g,k,h)) == results.get((f,g),(0,0))
                        compared += 1
    return compared


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--min", type=int, default=32)
    parser.add_argument("--max", type=int, default=40)
    parser.add_argument("--kmin", type=int, default=7)
    parser.add_argument("--kmax", type=int, default=15)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--small",action="store_true")
    args = parser.parse_args()
    assert args.max <= ROWS
    if args.small:
        print("direct permutation test:",validate_small(),"matched",file=sys.stderr)
    out = args.output.open("w", newline="") if args.output else sys.stdout
    writer = csv.writer(out)
    writer.writerow(["d","order3","fix2","fix3","fixk","genus","all_pairs","transitive_pairs"])
    for d in range(args.min,args.max+1):
        if not any(d%i == 0 for i in range(2,isqrt(d)+1)):
            continue
        start = perf_counter()
        rows = 0
        for k in range(args.kmin,args.kmax+1):
            for f in fixed_range(d,2,d-1):
                for g in fixed_range(d,3,d-1):
                    for h in fixed_range(d,k,d-1):
                        if min(f,g,h)==0 or k==6:
                            continue
                        a,b,c = counts(d,f,g,k,h)
                        if min(a+f,b+g,c+h)<3:
                            continue
                        e = a+2*b+(k-1)*c - 2*d + 2
                        if e < 0 or e%2:
                            continue
                        t = connected(d,f,g,k,h)
                        writer.writerow([d,k,f,g,h,e//2,all_pairs(d,f,g,k,h),t])
                        out.flush()
                        rows += 1
        print(f"d={d} passports={rows} seconds={perf_counter()-start:.2f}",file=sys.stderr,flush=True)


if __name__ == "__main__":
    main()
