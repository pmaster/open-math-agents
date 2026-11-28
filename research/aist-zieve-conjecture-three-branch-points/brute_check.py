"""Validate every (2,3,arbitrary order) class product in S_n for n <= 8."""
from collections import Counter
from itertools import permutations
from math import factorial, prod
from mixed import any_partition, all_pairs, transitive
from passports import characters, cycle_type, few_fixed_character, fixed_range


def direct(n):
    involutions, rotations = [], []
    for p in permutations(range(n)):
        parts=cycle_type(p)
        if set(parts)<={1,2}:
            involutions.append((p,parts.count(1)))
        if set(parts)<={1,3}:
            rotations.append((p,parts.count(1)))
    total, connected = Counter(),Counter()
    for a,f in involutions:
        for b,g in rotations:
            c=tuple(a[x] for x in b)
            key=(f,g,tuple(cycle_type(c)))
            total[key]+=1
            orbit,stack={0},[0]
            while stack:
                i=stack.pop()
                for j in (a[i],b[i]):
                    if j not in orbit:
                        orbit.add(j)
                        stack.append(j)
            if len(orbit)==n:
                connected[key]+=1
    checked=0
    for c in any_partition(n,n):
        z=prod(s**m * factorial(m) for s,m in Counter(c).items())
        class_size=factorial(n)//z
        for f in fixed_range(n,2,n):
            for g in fixed_range(n,3,n):
                key=f,g,c
                assert class_size*all_pairs(*key)==total[key]
                assert class_size*transitive(*key)==connected[key]
                checked+=1
    return checked


if __name__=='__main__':
    print(sum(direct(n) for n in range(1,9)),'all-product and transitive class counts matched')
    nchar=0
    for n in range(1,17):
        shapes=characters(1,n,0)
        for r in (2,3,4):
            for f in fixed_range(n,r,n):
                a=(n-f)//r
                column=characters(r,a,f)
                for s in shapes:
                    assert few_fixed_character(s,r,a,f)==column.get(s,0)
                    nchar+=1
    print(nchar,'sparse character values matched')
