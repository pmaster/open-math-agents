from collections import Counter
from random import Random


def check(size, path):
    side = 2 * size
    assert len(path) == 4 * size + 1
    assert len(set(path)) == len(path)
    assert path[0][1] == 0 and path[-1] == (side-path[0][0], side)
    assert 0 < path[0][0] < side
    assert all(0 < x < side and 0 < y < side for x, y in path[1:-1])
    assert all(abs(x-u) + abs(y-v) == 1 for (x, y), (u, v) in zip(path, path[1:]))
    assert sum(x * (v-y) for (x, y), (u, v) in zip(path, path[1:])) == 2 * size**2


def families(size):
    side = 2 * size
    for q in range(1, side):
        start = (q, 0)
        end = side - q, side
        def visit(path):
            x, y = path[-1]
            rem = 4 * size - len(path) + 1
            if abs(x-end[0]) + abs(y-end[1]) > rem:
                return
            if rem == 0:
                if path[-1] == end and sum(x*(v-y) for (x,y),(u,v) in zip(path,path[1:])) == 2*size**2:
                    check(size, path)
                    yield tuple(path)
                return
            for u, v in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                if (u,v) in path:
                    continue
                if not (0 < u < side and 0 < v < side) and not (rem == 1 and (u, v) == end):
                    continue
                yield from visit(path+[(u,v)])
        yield from visit([start])


def filler(r):
    half = [(2, 0), (2, 1), (1, 1), (1, 2)]
    half.extend((i, 2) for i in range(2, r+1))
    half.extend((r, j) for j in range(3, r+1))
    path = half + [(2*r-x, 2*r-y) for x, y in reversed(half[:-1])]
    check(r, path)
    return path


def glue(pieces):
    sizes = [(len(p)-1)//4 for p in pieces]
    delta = [p[-1][0]-p[0][0] for p in pieces]
    x = sum(sizes) - sum(delta)//2
    y = 0
    total = []
    for s, d, path in zip(sizes, delta, pieces):
        translated = [(x+u-path[0][0], y+v) for u, v in path]
        if total:
            assert total[-1] == translated[0]
        total.extend(translated[bool(total):])
        x += d
        y += 2*s
    check(sum(sizes), total)


random = Random(0)
for n, expected in [(2, 2), (3, 122)]:
    paths = list(families(n))
    counts = Counter(p[0][0] for p in paths)
    print(n, len(paths), sorted(counts.items()))
    assert sum(counts.values()) == expected
    for q in counts:
        choices = [p for p in paths if p[0][0] == q]
        for r in range(3, 29):
            for m in range(1, 6):
                halves = [random.choice(choices) for _ in range(2*m)]
                glue(halves[:m] + [filler(r)] + halves[m:])
