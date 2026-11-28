"""Check the 13-dart insertion, a three-parameter example and optional seed TSV.

Examples:
    python verify_insertion.py
    python verify_insertion.py witnesses.tsv --markers marks.tsv
"""
import argparse
import base64
from collections import Counter, defaultdict
import csv
from itertools import product
from math import gcd
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def from_cycles(size, words):
    result = list(range(size))
    for word in words:
        for i, j in zip(word, word[1:] + word[:1]):
            result[i] = j
    return result


def cycles(p):
    check(sorted(p) == list(range(len(p))), "Invalid permutation")
    pending = set(range(len(p)))
    result = []
    for start in range(len(p)):
        if start not in pending:
            continue
        cycle = []
        v = start
        while v in pending:
            cycle.append(v)
            pending.remove(v)
            v = p[v]
        result.append(tuple(cycle))
    return result


def product_map(a, b):
    return [a[y] for y in b]


def connected(a, b):
    orbit = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for w in (a[v], b[v]):
            if w not in orbit:
                orbit.add(w)
                stack.append(w)
    return len(orbit) == len(a)


GADGET_A = from_cycles(13, [(1, 2), (3, 12), (4, 7), (5, 9), (6, 10), (8, 11)])
GADGET_B = from_cycles(13, [(0, 2, 12), (3, 7, 11), (4, 9, 6), (5, 10, 8)])


def insert(a, b, v):
    """The gadget's 0 is the existing mark v. Its labels 1..12 are new."""
    check(b[v] == v, "The chosen dart must be fixed by B")
    labels = [v, *range(len(a), len(a) + 12)]
    new_a = list(a) + [labels[GADGET_A[i]] for i in range(1, 13)]
    new_b = list(b) + [labels[GADGET_B[i]] for i in range(1, 13)]
    new_b[v] = labels[GADGET_B[0]]
    return new_a, new_b, labels[1]


def cycle_lengths(p):
    return tuple(sorted(map(len, cycles(p))))


def validate_insert(a, b, v):
    new_a, new_b, next_mark = insert(a, b, v)
    old = product_map(a, b)
    first, last = len(a), len(new_a) - 1
    expected = old + list(range(first + 1, last + 1)) + [old[v]]
    expected[v] = first
    check(product_map(new_a, new_b) == expected, "Face splice disagrees at some dart")
    check(cycle_lengths(new_a) == tuple(sorted(cycle_lengths(a) + (2,) * 6)),
          "Involution gained the wrong cycles")
    check(cycle_lengths(new_b) == tuple(sorted(cycle_lengths(b) + (3,) * 4)),
          "Order-three permutation gained the wrong cycles")
    check(new_b[next_mark] == next_mark and connected(new_a, new_b),
          "New mark or transitivity failed")
    return new_a, new_b, next_mark


def sample():
    a = [v ^ 1 if v < 32 else v for v in range(33)]
    b = from_cycles(33, [(0, 31, 3), (2, 22, 27), (4, 28, 17), (5, 9, 14),
                          (7, 18, 20), (8, 19, 23), (11, 25, 32), (12, 15, 24),
                          (13, 30, 29), (16, 26, 21)])
    return a, b


def check_example():
    check(product_map(GADGET_A, GADGET_B) == [*range(1, 13), 0], "Gadget face")
    check(cycle_lengths(GADGET_A) == (1,) + (2,) * 6, "Gadget involution")
    check(cycle_lengths(GADGET_B) == (1,) + (3,) * 4, "Gadget order-three generator")
    for steps in product(range(4), repeat=3):
        a, b = sample()
        marks = [6, 1, 10]
        for axis, repeats in enumerate(steps):
            for _ in range(repeats):
                a, b, marks[axis] = validate_insert(a, b, marks[axis])
        expected = sorted([4, 5, *(L + 12*n for L, n in zip((6, 7, 11), steps))])
        check(cycle_lengths(product_map(a, b)) == tuple(expected), "Mixed insertion face lengths")
        check(len(a) == 33 + 12*sum(steps) and connected(a, b), "Example degree or orbit")
    print("Gadget and 64 mixed insertion examples checked.")


def always_admissible(third, marked):
    rest = list(third)
    rest.remove(marked)
    h = gcd(*rest)
    check(h > 0, "Expected at least two faces")
    for p in (2, 3):
        while h % p == 0:
            h //= p
    return h == 1


def audit_seeds(path, marker_path):
    stats = defaultdict(Counter)
    possible = defaultdict(set)
    marker_rows = []
    seen = set()
    with path.open(encoding="utf-8-sig", newline="") as source:
        for record in csv.DictReader(source, delimiter="\t"):
            d, f, g = (int(record[k]) for k in ("d", "fix2", "fix3"))
            third = tuple(map(int, record["third"].split()))
            key = d, f, g, third
            check(key not in seen, "Duplicate passport")
            seen.add(key)
            a = [v ^ 1 if v < d-f else v for v in range(d)]
            b = list(base64.b64decode(record["b_base64"], validate=True))
            check(len(b) == d and connected(a, b), "Invalid seed degree or orbit")
            check(cycle_lengths(a) == (1,)*f + (2,)*((d-f)//2), "Invalid involution")
            check(cycle_lengths(b) == (1,)*g + (3,)*((d-g)//3), "Invalid order-three generator")
            faces = cycles(product_map(a, b))
            check(tuple(sorted(map(len, faces))) == third and gcd(*third) == 1, "Invalid seed faces")
            marked = set()
            examples = []
            count = stats[d]
            count["seeds"] += 1
            for face in faces:
                fixed = [v for v in face if b[v] == v]
                if not fixed:
                    continue
                marked.add(len(face))
                count["darts"] += len(fixed)
                count["faces"] += 1
                examples.append(f"{len(face)}:{','.join(map(str, fixed))}")
                for v in fixed:
                    validate_insert(a, b, v)
            admissible = sorted(n for n in marked if always_admissible(third, n))
            possible[d].update(marked)
            count["marks"] += len(marked)
            count["all_steps"] += len(admissible)
            count["all_step_seeds"] += bool(admissible)
            marker_rows.append([d, f, g, record["third"], " ".join(examples),
                                " ".join(map(str, sorted(marked))), " ".join(map(str, admissible))])
    columns = ("seeds", "darts", "faces", "marks", "all_steps", "all_step_seeds")
    print("degree", *columns)
    for d, count in sorted(stats.items()):
        print(d, *(count[column] for column in columns))
        check(possible[d] == set(range(4, d)), f"Incomplete reported width range at {d}")
    totals = sum(stats.values(), Counter())
    print("total", *(totals[column] for column in columns))
    check(tuple(totals[c] for c in columns) == (8656, 20283, 14301, 13735, 13446, 8559),
          "Combined certificate totals differ")
    if marker_path:
        with marker_path.open("w", newline="", encoding="utf-8") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("d", "fix2", "fix3", "third", "face_length:fixed_darts",
                             "marked_lengths", "all_step_lengths"))
            writer.writerows(marker_rows)
    print("All 20,283 fixed-dart splices checked as full permutations.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("witnesses", nargs="?", type=Path)
    cli.add_argument("--markers", type=Path)
    args = cli.parse_args()
    check_example()
    if args.witnesses:
        audit_seeds(args.witnesses, args.markers)
