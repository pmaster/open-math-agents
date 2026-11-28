"""Explicit mixed-valence polygon construction with a one-face tree and chords."""
from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import chain
from passports import cycle_type


def one_face(valences,f,h):
    n=sum(valences)
    v=len(valences)
    assert v>=1 and n-2*(v-1)==f+4*h and f>=1
    starts=[]
    x=list(range(n))
    y=list(range(n))
    first=0
    for m in valences:
        starts.append(first)
        y[first:first+m]=list(range(first+1,first+m))+[first]
        first+=m
    if v>1:
        # Decode a Prufer word in which vertex i occurs at most m_i-1
        # times, so its incident edges use distinct darts at that vertex.
        word=list(chain.from_iterable([i]*(m-1) for i,m in enumerate(valences)))[:v-2]
        assert len(word)==v-2
        deg=Counter(word)
        leaves=[i for i in range(v) if i not in deg]
        heapify(leaves)
        def edge(i,j):
            p,q=starts[i],starts[j]
            starts[i]+=1
            starts[j]+=1
            x[p],x[q]=q,p
        for j in word:
            edge(heappop(leaves),j)
            deg[j]-=1
            if not deg[j]:
                heappush(leaves,j)
        edge(*leaves)
    for _ in range(h):
        i=0
        free=[]
        for j in range(n):
            if x[i]==i:
                free.append(i)
                if len(free)==4:
                    break
            i=x[y[i]]
        a,b,c,d=free
        x[a],x[c],x[b],x[d]=c,a,d,b
    assert cycle_type([x[i] for i in y])==[n]
    return x,y


def add(x,y,n):
    q=len(x)
    x.extend(range(q,q+n))
    y.extend(range(q,q+n))
    return list(range(q,q+n))


def generate(f,bs,cs):
    d=sum(bs)
    cs=sorted(cs)
    assert sum(cs)==d and d>=f>=1 and (d-f)%2==0 and bs.count(1)>=1
    g=bs.count(1)
    h2=(d-f)//2-len(bs)-len(cs)+2
    assert h2>=0 and h2%2==0
    h=h2//2
    small=cs[:-1]
    r=small.count(1)
    s=sum(small)
    choice=sorted(m for m in bs if m>=3)[:s]
    if len(choice)<s:
        return None
    e=sum(m-2 for m in choice)-2*len(small)+r
    if e>f+g-1:
        return None
    u=min(e,f-1)
    v=e-u
    remain=list(bs)
    for m in choice:
        remain.remove(m)
    remain=[m for m in remain if m>1]+[1]*(g+r-v)
    x,y=one_face(remain,f-u,h)
    anchor=next(i for i,z in enumerate(x) if i==z)
    reserves=[i for i,z in enumerate(y) if i==z][:r]
    sizes=iter(choice)
    def fill_port(p):
        nonlocal v
        if v:
            q,=add(x,y,1)
            x[p],x[q]=q,p
            v-=1
    for m in (m for m in small if m>=2):
        fwd,bwd,ports=[],[],[]
        for j in range(m):
            vertex=add(x,y,next(sizes))
            x0,x1,*pp=vertex
            fwd.append(x0)
            bwd.append(x1)
            ports.extend(pp)
            for i,q in zip(vertex,vertex[1:]+vertex[:1]):
                y[i]=q
        for i,j in zip(bwd,fwd[1:]+fwd[:1]):
            x[i],x[j]=j,i
        p,z,*extras=ports
        x[anchor],x[p]=p,anchor
        anchor=z
        for other in extras:
            fill_port(other)
    for base in reserves:
        new=add(x,y,next(sizes)-1)
        t,q,*extras=new
        x[t],x[q]=q,t
        word=[base]+new
        for i,j in zip(word,word[1:]+word[:1]):
            y[i]=j
        for other in extras:
            fill_port(other)
    assert not v and len(x)==d
    assert cycle_type(x)==[1]*f+[2]*((d-f)//2)
    assert cycle_type(y)==sorted(bs)
    assert cycle_type([x[i] for i in y])==cs
    orbit,stack={0},[0]
    while stack:
        i=stack.pop()
        for j in (x[i],y[i]):
            if j not in orbit:
                orbit.add(j)
                stack.append(j)
    assert len(orbit)==d
    return x,y


if __name__=='__main__':
    from itertools import combinations_with_replacement
    covered=0
    valences=set()
    # Enumerate independently by specifying the nontrivial B cycles, its
    # fixed points, the small faces and genus; Riemann-Hurwitz then fixes f.
    for ncycles in range(1,9):
        for nonfixed in combinations_with_replacement(range(2,7),ncycles):
            for g in (1,2):
                d=sum(nonfixed)+g
                for small in ((),(1,),(2,),(3,),(1,2),(2,3),(1,2,2),(2,3,3)):
                    for h in (0,1):
                        f=sum(m-2 for m in nonfixed)-g-2*len(small)+2-4*h
                        L=d-sum(small)
                        if f<1 or L<max(small,default=1):
                            continue
                        if generate(f,list(nonfixed)+(g*[1]),[*small,L]):
                            covered+=1
                            valences.update(nonfixed)
    print(covered,'mixed-valence passports generated and verified, nontrivial B parts',sorted(valences))
