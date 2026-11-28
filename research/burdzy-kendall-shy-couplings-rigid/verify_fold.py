"""Check the folded graph generators and geometry of the two prisms on a grid.

This checks the discrete analogue. The continuum proof is in README.md.
"""

from collections import Counter
from itertools import product


def verify(scale):
    side = 10 * scale
    base = {(x, y) for x, y in product(range(side), repeat=2)
            if not (4 * scale <= x < 6 * scale and 4 * scale <= y < 6 * scale)}

    def fold(cell):
        x, y, _ = cell
        return min(x, 2 * side - 1 - x), y

    def half_turn(cell):
        x, y = cell
        return side - 1 - x, side - 1 - y

    cells = {(x, y, z) for x, y in base for z in range(2 * scale)}
    cells.update((2 * side - 1 - x, y, z) for x, y in base for z in range(scale))
    assert set(Counter(map(fold, cells)).values()) == {3 * scale}
    assert {half_turn(u) for u in base} == base
    # Center distances expressed in grid units; the closure's lower bound is 2.
    assert all(sum((a - b) ** 2 for a, b in zip(u, half_turn(u))) >= (2 * scale) ** 2
               for u in base)

    def neighbors(point):
        for axis in range(len(point)):
            for step in (-1, 1):
                other = list(point)
                other[axis] += step
                yield tuple(other)

    for p in cells:
        u = fold(p)
        projected_rates = Counter(fold(q) for q in neighbors(p) if q in cells and fold(q) != u)
        base_rates = Counter(v for v in neighbors(u) if v in base)
        assert projected_rates == base_rates, (p, projected_rates, base_rates)
    return len(base), len(cells)


if __name__ == "__main__":
    for scale in (1, 2, 3, 4):
        size, lifted = verify(scale)
        print(f"Scale {scale}: all {lifted} prism cells project to the correct generator on {size} base cells.")
