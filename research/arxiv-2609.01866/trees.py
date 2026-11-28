"""Check the two fixed forests used to give nonisomorphic underlying graphs."""
from collections import Counter

A = ((0,6),(0,9),(1,0),(1,2),(1,5),(2,3),(3,4),(6,7),(7,8))
B = ((0,7),(1,0),(1,2),(1,5),(2,3),(2,4),(5,6),(7,8),(8,9))

def histogram(edges):
    return Counter((mask.bit_count(),sum(bool(mask & (1<<x)) and bool(mask & (1<<y))
                   for x,y in edges)) for mask in range(1<<10))

def diameter(edges):
    nbr = [{y for x,y in (*edges,*((v,u) for u,v in edges)) if x==i}
           for i in range(10)]
    largest=0
    for start in range(10):
        reached={start}
        frontier={start}
        d=0
        while len(reached) < 10:
            frontier={q for x in frontier for q in nbr[x]}-reached
            if not frontier:
                raise ValueError("Disconnected")
            reached.update(frontier)
            d+=1
        largest=max(largest,d)
    return largest

assert histogram(A) == histogram(B)
assert (diameter(A),diameter(B)) == (7,6)
print("All 1024 induced subsets checked. Tree diameters are 7 and 6.")
