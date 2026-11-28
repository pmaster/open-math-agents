"""Exhaustive third partitions for bounded orders (2,3,k), including mixed divisors."""
import argparse
import csv
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, gcd, isqrt, lcm
from pathlib import Path
import sys
from time import perf_counter
from passports import EMPTY, FACT, ROWS, characters, connected, fixed_range, hook_product, rim_add


@lru_cache(maxsize=8)
def char_c(c):
    if not c:
        return {EMPTY:1}
    return rim_add(char_c(c[:-1]),c[-1])


@lru_cache(maxsize=6)
def ab(n,f,g):
    aa = characters(2,(n-f)//2,f)
    bb = characters(3,(n-g)//3,g)
    if len(aa) > len(bb):
        aa,bb = bb,aa
    return {s:x*bb[s]*hook_product(s) for s,x in aa.items() if s in bb}


def parity_triangle(n,f,g,c):
    x,y,z = (n-f)//2,2*((n-g)//3),n-len(c)
    return (x+z)%2==0 and 2*max(x,y,z)<=x+y+z


@lru_cache(maxsize=None)
def all_pairs(f,g,c):
    n = sum(c)
    if not parity_triangle(n,f,g,c):
        return 0
    if len(c)==n:
        # ab = id requires a = b = id, as their orders divide 2 and 3.
        return int(f==g==n)
    w,cc = ab(n,f,g),char_c(c)
    if len(w)>len(cc):
        w,cc=cc,w
    a,b = (n-f)//2,(n-g)//3
    z = (2**a*FACT[a]*FACT[f])*(3**b*FACT[b]*FACT[g])
    count,rem = divmod(sum(x*cc[s] for s,x in w.items() if s in cc),z)
    assert not rem and count>=0
    return count


@lru_cache(maxsize=None)
def pieces(c):
    # Distinguish one particular cycle of the maximum occurring length.
    cnt = Counter(c[:-1])
    sizes = list(cnt)
    answer=[]
    for selected in product(*(range(cnt[s]+1) for s in sizes)):
        left,right=[c[-1]],[]
        multiplicity=1
        for s,j in zip(sizes,selected):
            left.extend([s]*j)
            right.extend([s]*(cnt[s]-j))
            multiplicity*=comb(cnt[s],j)
        if right:
            answer.append((tuple(sorted(left)),tuple(right),multiplicity))
    return answer


@lru_cache(maxsize=None)
def transitive(f,g,c):
    n=sum(c)
    if not parity_triangle(n,f,g,c) or (n-f)//2+2*((n-g)//3)+n-len(c)<2*n-2:
        return 0
    total=all_pairs(f,g,c)
    if not total:
        return 0
    for left,right,mult in pieces(c):
        m=sum(left)
        for ff in fixed_range(m,2,f):
            if f-ff>n-m:
                continue
            for gg in fixed_range(m,3,g):
                if g-gg>n-m:
                    continue
                t=transitive(ff,gg,left)
                if t:
                    total-=mult*t*all_pairs(f-ff,g-gg,right)
    assert total>=0
    return total


def partitions(d,k,cap,minimum=1):
    if d==0:
        yield ()
    elif cap and d<=cap*k:
        for i in range(minimum,min(d,k)+1):
            if k%i==0:
                for p in partitions(d-i,k,cap-1,i):
                    yield (i,)+p


def any_partition(n,cap,minimum=1):
    if n==0:
        yield ()
    elif cap and minimum<=n:
        for part in range(minimum,n+1):
            for p in any_partition(n-part,cap-1,part):
                yield (part,)+p


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--min',type=int,default=32)
    parser.add_argument('--max',type=int,default=40)
    parser.add_argument('--kmin',type=int,default=7)
    parser.add_argument('--kmax',type=int,default=15)
    parser.add_argument('--all-orders',action='store_true')
    parser.add_argument('--length',type=int,default=0)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    assert 6<args.kmin<=args.kmax and args.max<=ROWS
    with args.output.open('w',newline='') as fp:
        writer=csv.writer(fp)
        writer.writerow(['d','k','fix2','fix3','third_partition','genus','all_pairs','transitive_pairs'])
        for d in range(args.min,args.max+1):
            if not any(d%i==0 for i in range(2,isqrt(d)+1)):
                continue
            start=perf_counter()
            rows=[]
            # Riemann-Hurwitz bounds the sum of the three lengths by
            # d+2. The first two lengths are at least d/2 and d/3.
            cap=min(d//6+2, args.length) if args.length else d//6+2
            if args.all_orders:
                candidates=((lcm(*c),c) for c in any_partition(d,cap))
            else:
                candidates=((k,c) for k in range(args.kmin,args.kmax+1)
                            for c in partitions(d,k,cap) if lcm(*c)==k)
            for k,c in candidates:
                correct_length = len(c)==args.length if args.length else len(c)>=3
                if not correct_length or k in (1,6) or gcd(*c)!=1:
                    continue
                for f in fixed_range(d,2,d-1):
                    for g in fixed_range(d,3,d-1):
                        if min(f,g)==0:
                            continue
                        e=(d-f)//2+2*((d-g)//3)+d-len(c)-2*d+2
                        if e>=0 and e%2==0:
                            rows.append((f,g,k,c,e//2))
            for f,g,k,c,genus in sorted(rows):
                ans=transitive(f,g,c)
                if set(c)<={1,k}:
                    assert ans==connected(d,f,g,k,c.count(1))
                writer.writerow([d,k,f,g,' '.join(map(str,c)),genus,all_pairs(f,g,c),ans])
                fp.flush()
            print(f'd={d} passports={len(rows)} seconds={perf_counter()-start:.2f}',flush=True)


if __name__=='__main__':
    main()
