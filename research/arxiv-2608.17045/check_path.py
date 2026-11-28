from fractions import Fraction
from itertools import product
from math import prod
from collections import deque

primes = (2,3,5,41,43,47,613,617)
a = (10,7,5,1,1,1,1,1)
b = (13,8,4,2,2,2,0,0)
all_states = list(product(*(range(min(x,y),max(x,y)+1) for x,y in zip(a,b))))
def num(v):
    return prod(p**e for p,e in zip(primes,v))
def tau(v):
    return prod(e+1 for e in v)

def connects(level):
    queue = deque([a])
    seen = {a}
    while queue:
        x = queue.popleft()
        if x == b:
            return True
        for i in range(len(x)):
            if x[i] == b[i]:
                continue
            y = list(x)
            y[i] += 1 if x[i]<b[i] else -1
            y=tuple(y)
            if y not in seen and num(y)<=num(b) and tau(y)>=level:
                seen.add(y)
                queue.append(y)
    return False
levels=sorted({tau(x) for x in all_states if num(x)<=num(b)}, reverse=True)
best=next(level for level in levels if connects(level))
print('states',len(all_states),'positive side of threshold',connects(best),'one above',connects(best+1),'ratio',Fraction(best,tau(a)))
assert best == 8424 and tau(a)==16896 and 2*best<tau(a)
