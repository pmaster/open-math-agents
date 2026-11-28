"""Construct a transitive permutation pair for a sufficient infinite (2,3) family."""
import csv
import argparse
from pathlib import Path
from passports import cycle_type


def extend(a,b,n):
    old=len(a)
    a.extend(range(old,old+n))
    b.extend(range(old,old+n))
    return old


def single_face(f,g,h):
    """Cycle counts (fixed a, fixed b, genus) with ab a single cycle."""
    assert f>=1 and g>=1 and h>=0
    a,b=[0],[0]
    fixed=0
    for i in range(f-1+g-1):
        # Pin a new Y-shaped 3-cycle to the marked a-fixed dart. For
        # the last g-1 insertions, put a b-fixed leaf on one arm.
        leaf=i>=f-1
        u=extend(a,b,4 if leaf else 3)
        a[fixed],a[u]=u,fixed
        b[u:u+3]=[u+1,u+2,u]
        fixed=u+1
        if leaf:
            a[u+2],a[u+3]=u+3,u+2
    for _ in range(h):
        u=extend(a,b,12)
        q=[fixed]+list(range(u,u+12))
        for i,j in [(0,6),(1,7),(2,11),(3,12),(4,10),(5,9)]:
            a[q[i]],a[q[j]]=q[j],q[i]
        for i in (1,4,7,10):
            b[q[i]],b[q[i+1]],b[q[i+2]]=q[i+1],q[i+2],q[i]
        fixed=q[8]
    return a,b,fixed


def make(f,g,c):
    """Return None outside the sufficient criterion; otherwise return a,b."""
    c=sorted(c)
    d=sum(c)
    assert f>=1 and g>=1 and f<=d and g<=d
    assert (d-f)%2==(d-g)%3==0
    a2,b3=(d-f)//2,(d-g)//3
    twoh=a2+2*b3-d-len(c)+2
    assert twoh>=0 and twoh%2==0
    h=twoh//2
    small=c[:-1]
    r=small.count(1)
    E=sum(max(j-2,0) for j in small)
    if E>f+g-2+int(r>0):
        return None
    allocate_a=min(f-1,E)
    allocate_b=E-allocate_a
    a,b,anchor=single_face(f-allocate_a,g+r-allocate_b,h)
    assert sum(i==x for i,x in enumerate(b))>=r
    reserved=[i for i,x in enumerate(b) if i==x][:r]
    for l in (part for part in small if part>=2):
        extra_leaves=min(allocate_b,l-2)
        allocate_b-=extra_leaves
        u=extend(a,b,3*l+extra_leaves)
        # Polygon vertex j has darts F_j,E_j,P_j in rotation order.
        # Pair E_j with F_(j+1). Join P_0 to the anchor. P_1 is left
        # a-fixed for the next polygon.
        for j in range(l):
            fj,ej,pj=u+3*j,u+3*j+1,u+3*j+2
            fnext=u+3*((j+1)%l)
            b[fj],b[ej],b[pj]=ej,pj,fj
            a[ej],a[fnext]=fnext,ej
            if 2<=j<2+extra_leaves:
                q=u+3*l+j-2
                a[pj],a[q]=q,pj
        p0=u+2
        a[anchor],a[p0]=p0,anchor
        anchor=u+5
    for v in reserved:
        s=extend(a,b,2)
        a[s],a[s+1]=s+1,s
        b[v],b[s],b[s+1]=s,s+1,v
    assert len(a)==d and allocate_b==0
    return a,b


def validate(f,g,c):
    w=make(f,g,c)
    if w is None:
        return False
    a,b=w
    d=len(a)
    assert cycle_type(a)==[1]*f+[2]*((d-f)//2)
    assert cycle_type(b)==[1]*g+[3]*((d-g)//3)
    assert cycle_type([a[x] for x in b])==sorted(c)
    orbit,stack={0},[0]
    while stack:
        i=stack.pop()
        for j in (a[i],b[i]):
            if j not in orbit:
                stack.append(j)
                orbit.add(j)
    assert len(orbit)==d
    return True


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--csv',type=Path)
    args=parser.parse_args()
    seen=set()
    genuses=set()
    tested=passed=0
    paths=[args.csv] if args.csv else sorted(Path(__file__).resolve().parent.glob('*.csv'))
    for p in paths:
        with p.open(newline='') as fp:
            for row in csv.DictReader(fp):
                if 'third_partition' not in row:
                    continue
                c=tuple(map(int,row['third_partition'].split()))
                f,g=int(row['fix2']),int(row['fix3'])
                key=f,g,c
                if key in seen:
                    continue
                seen.add(key)
                tested+=1
                if validate(f,g,c):
                    passed+=1
                    genuses.add(int(row['genus']))
    print(passed,'constructed triples among',tested,'distinct character-table cases, genera',sorted(genuses))
    # In this family the genus can be chosen freely while any specified
    # non-distinguished face sizes and admissible fixed counts stay fixed.
    for h in range(10):
        f,g=5,6
        cs=[1,1,2,2,3,4,5]
        b3=f+g+2*len(cs)-2+4*h
        d=3*b3+g
        assert validate(f,g,cs+[d-sum(cs)])
    print('explicit arbitrary-genus sample verified for genera 0 through 9')
    assert validate(1,1,[9,3,1])
    print('singleton equality case (9,3,1), f=g=1 verified')
