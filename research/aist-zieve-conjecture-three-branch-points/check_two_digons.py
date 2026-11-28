"""Realize the three partitions in the two-digon example for any odd n >= 3."""
from verify import cycle_type


def check(n):
    if n < 3 or n % 2 == 0:
        raise ValueError("Choose an odd integer at least three.")
    degree = n + 16
    x = list(range(degree))
    y = list(range(degree))

    def cycle(permutation, labels):
        for i, j in zip(labels, labels[1:] + labels[:1]):
            permutation[i] = j

    cycle(x, list(range(n)))
    cycle(y, list(range(n - 1, n + 4)))
    anchor = n
    for first in [n + 4, n + 10]:
        a, b, p, c, d, q = range(first, first + 6)
        cycle(y, [a, b, p])
        cycle(y, [c, d, q])
        for i, j in [(b, c), (d, a), (anchor, p)]:
            x[i], x[j] = j, i
        anchor = q
    product = [x[y[i]] for i in range(degree)]
    assert cycle_type(x) == (1,) * 4 + (2,) * 6 + (n,)
    assert cycle_type(y) == (1,) * (n-1) + (3,) * 4 + (5,)
    assert cycle_type(product) == (2, 2, n+12)
    pending = [0]
    reached = {0}
    while pending:
        i = pending.pop()
        for j in (x[i], y[i]):
            if j not in reached:
                reached.add(j)
                pending.append(j)
    assert len(reached) == degree
    return degree


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    print(f"Verified the transitive example at degree {check(args.n)}.")
