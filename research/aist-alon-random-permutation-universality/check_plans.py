"""Exhaustive six-letter check of the colored-packet scheduler and shift supports.

Run with Python 3 and no dependencies. Each active packet uses a rational,
state-dependent acceptance interval. This tests the transfer's scheduling
and locality; it does not approximate the optimal-stopping constants or
estimate the asymptotic failure probability.
"""
from collections import Counter
from itertools import permutations, product
from random import Random
from time import perf_counter


K = 6
NCHUNKS = 3
COLORS = range(3)
SHIFTS = tuple(product(range(3), (0, 2, 5)))
STRIDE = 48
SCALE = 1_000_003


def cloud():
    """A fixed finite marked point array; deliberately contains empty cells."""
    rng = Random(680329)
    cells = {}
    locations = []
    for band in range(5):
        for unit in range(STRIDE):
            n = rng.choice((0, 0, 1, 1, 1, 2, 2, 3))
            locations.extend([(band, unit)]*n)
    offsets = rng.sample(range(1, SCALE), len(locations))
    values = rng.sample(range(1, SCALE), len(locations))
    for (band, unit), x, y in zip(locations, offsets, values):
        cells.setdefault((band,unit), []).append((unit*SCALE+x, y))
    for points in cells.values():
        points.sort()
    return cells


def global_plan(pi, m, colors):
    order = sorted(range(NCHUNKS), key=lambda j: (colors[j], j))
    members = [set() for _ in range(K//m)]
    for i, r in enumerate(pi):
        members[r//m].add(i//2)
    active = tuple(len({colors[j] for j in c})==len(c) for c in members)
    # Deterministic positive widths with rounding/boundaries and different
    # histories. Narrow windows force failures and generous ones permit hits.
    widths = tuple(3 + (pi[2*j]+2*pi[2*j+1]+colors[j])%6 for j in range(3))
    starts = (0,widths[0],widths[0]+widths[1])
    earlier = []
    for j in range(3):
        used = {r//m for r in pi[2*j:2*j+2] if active[r//m]}
        earlier.append({h for q in used for h in members[q] if colors[h]<colors[j]})
    return order,active,earlier,widths,starts


def global_run(pi,m,plan,offset,window):
    """Pass through chronological candidates in whole strips, by color."""
    order,active,pre,widths,starts = plan
    dr,dt=offset
    outputs={}
    committed={}
    for j in order:
        if any(outputs[h][0]!='ok' for h in pre[j]):
            outputs[j]=('blocked',())
            continue
        local=[]
        pos=2*j
        r=pi[pos]
        history=dict(committed)
        for x,band,y in window[starts[j]+dt,widths[j]]:
            q=r//m
            if band!=q+dr:
                continue
            if active[q]:
                sent = {k:z for k,z in history.items() if k//m==q}
                before = [k for k in sent if k<r]
                after = [k for k in sent if k>r]
                lr = max(before,default=q*m-1)
                ur = min(after,default=(q+1)*m)
                lo=sent.get(lr,0)
                hi=sent.get(ur,SCALE)
                # Gap contains ur-lr-1 outstanding consecutive ranks.
                # Reserve one share for each smaller/larger outstanding rank.
                if not (lo<y<hi and (ur-lr)*(y-lo)>=(r-lr-1)*(hi-lo)
                        and (ur-lr)*(hi-y)>=(ur-r-1)*(hi-lo)):
                    continue
            elif not ((r%m)*SCALE <= m*y < (r%m+1)*SCALE):
                continue
            local.append((x,band,y))
            history[r]=y
            pos+=1
            if pos==2*j+2:
                break
            r=pi[pos]
        if len(local)==2:
            committed=history
            outputs[j]=('ok',tuple(local))
        else:
            outputs[j]=('timeout',tuple(local))
    return tuple(outputs[j] for j in range(3))


def descriptor(pi,m,colors,widths,starts,root):
    """Build a closure from incident requests, independently of global_plan."""
    dep={}
    enabled={}
    for j in range(3):
        pred=set()
        for index in (2*j,2*j+1):
            r=pi[index]
            same=[i//2 for i,x in enumerate(pi) if x//m==r//m]
            on=all(a==b or colors[a]!=colors[b] for a in same for b in same)
            enabled[r]=on
            if on:
                pred.update(h for h in same if colors[h]<colors[j])
        dep[j]=tuple(sorted(pred))
    todo=[root]
    closure=set()
    while todo:
        j=todo.pop()
        if j not in closure:
            closure.add(j)
            todo.extend(dep[j])
    # All data passed into a replay are explicitly local, including
    # active flags precomputed from the complete packet's effective order.
    rows={j:tuple((r,enabled[r]) for r in pi[2*j:2*j+2]) for j in closure}
    support=0
    capacity=0
    for j,entries in rows.items():
        labels={r//m for r,_ in entries}
        capacity+=len(labels)*widths[j]
        for q in labels:
            support |= ((1<<widths[j])-1)<<(q*STRIDE+starts[j])
    return (root, rows, {j:dep[j] for j in closure}, support,capacity)


def local_replay(desc,m,offset,widths,starts,cells):
    """Replay ancestors recursively, reading only allowed shifted cells."""
    root,rows,dep,support,_=desc
    dr,dt=offset
    allowed=support<<(dr*STRIDE+dt)
    read=0
    saved={}
    def solve(j):
        nonlocal read
        if j in saved:
            return saved[j]
        marks={}
        # Snapshot includes all transitive ancestors, even when an ancestor
        # has different active packets from the current chunk.
        for h in dep[j]:
            result, ancestral=solve(h)
            if result[0]!='ok':
                saved[j]=(('blocked',()),{})
                return saved[j]
            marks.update(ancestral)
        chosen=[]
        last=-1
        for r,on in rows[j]:
            q=r//m
            if on:
                # Compute endpoint thresholds from rank-sorted sentinels;
                # this arithmetic is separate from the streaming verifier.
                keys=[(q*m-1,0),((q+1)*m,SCALE)]
                keys.extend((rr,y) for rr,y in marks.items() if rr//m==q)
                keys.sort()
                for (a,low),(b,high) in zip(keys,keys[1:]):
                    if a<r<b:
                        break
                den=b-a
                lower=den*low+(r-a-1)*(high-low)
                upper=den*high-(b-r-1)*(high-low)
            else:
                lower=(r%m)*SCALE
                upper=lower+SCALE
                den=m
            hit=None
            for u in range(starts[j]+dt,starts[j]+dt+widths[j]):
                cell=(q+dr,u)
                bit=1<<(cell[0]*STRIDE+u)
                assert bit & allowed
                read |= bit
                for x,y in cells.get(cell,()):
                    ok=lower<=den*y<=upper if on else lower<=den*y<upper
                    if x>last and ok and (not on or low<y<high):
                        hit=(x,q+dr,y)
                        break
                if hit:
                    break
            if hit is None:
                saved[j]=(('timeout',tuple(chosen)),{})
                return saved[j]
            chosen.append(hit)
            last=hit[0]
            marks[r]=hit[2]
        saved[j]=(('ok',tuple(chosen)),marks)
        return saved[j]
    result=solve(root)[0]
    assert read & ~allowed==0
    return result


def main():
    start=perf_counter()
    cells=cloud()
    points=sorted((x,q,y) for (q,_),pp in cells.items() for x,y in pp)
    window={(start,width):tuple(p for p in points if start*SCALE<=p[0]<(start+width)*SCALE)
            for start in range(STRIDE-8) for width in range(3,9)}
    counts=Counter()
    by_m=Counter()
    for pi in permutations(range(K)):
        for m in (2,3):
            for colors in product(COLORS,repeat=3):
                plan=global_plan(pi,m,colors)
                _,_,pre,widths,starts=plan
                ds=[descriptor(pi,m,colors,widths,starts,j) for j in range(3)]
                reverse=any(h>j for j in range(3) for h in pre[j])
                # Independently enumerate translated physical supports and
                # compare with the footprint used to constrain local reads.
                for _,rows,_,support,capacity in ds:
                    memberships=Counter()
                    for dr,dt in SHIFTS:
                        physical={(q//m+dr,starts[j]+dt+i)
                                  for j,entries in rows.items() for q,_ in entries for i in range(widths[j])}
                        translated=sum(1<<(q*STRIDE+u) for q,u in physical)
                        assert translated==support<<(dr*STRIDE+dt)
                        memberships.update(physical)
                    assert max(memberships.values())<=min(capacity,len(SHIFTS))
                local_good=[set(),set(),set()]
                global_good=set()
                for shift in SHIFTS:
                    out=global_run(pi,m,plan,shift,window)
                    for j in range(3):
                        replay=local_replay(ds[j],m,shift,widths,starts,cells)
                        assert replay==out[j],(pi,m,colors,shift,j,replay,out[j])
                        counts['local '+replay[0]]+=1
                        if replay[0]=='ok':
                            local_good[j].add(shift)
                    counts['plan placements']+=1
                    if all(item[0]=='ok' for item in out):
                        selected=list(chain_points(out))
                        assert all(a[0]<b[0] for a,b in zip(selected,selected[1:]))
                        heights=[q*SCALE+y for _,q,y in selected]
                        ranks=tuple(sorted(heights).index(y) for y in heights)
                        assert ranks==pi
                        by_m[m]+=1
                        if reverse:
                            counts['successful reverse-time']+=1
                        global_good.add(shift)
                counts['colored plans']+=1
                assert global_good==set.intersection(*local_good)
                if all(local_good) and not global_good:
                    counts['separate successes without common shift']+=1
    assert counts['local blocked'] and counts['local timeout'] and counts['successful reverse-time']
    assert counts['separate successes without common shift']
    print('permutations:',720,'packet sizes: 2,3; colorings per size:',27,'shifts per plan:',len(SHIFTS))
    for k,v in counts.items():
        print(f'{k}: {v}')
    print('global successes by packet size:',dict(sorted(by_m.items())))
    print(f'elapsed: {perf_counter()-start:.2f}s')


def chain_points(outputs):
    for _,points in outputs:
        yield from points


if __name__=='__main__':
    main()
