# Degree-32 permutation certificates

Lean verifies every admissible degree-32 passport in which the first two permutations have orders 2 and 3. The third partition can have any number of parts. There are 874 passports. The final theorem constructs three permutations with the prescribed full cycle lengths, proves their product is the identity, and proves that their generated subgroup acts transitively.

The input is the companion file `witnesses.tsv`. The checker selects its degree-32 rows. It reads `b_base64` as 32 zero-based images in order and pairs the first `32-fix2` sheets consecutively for the first permutation. Permutation multiplication acts on the rightmost argument first.

## Run the check

Use Python 3.10 or newer and Lean's `elan` installer. From this directory, run

~~~sh
lake update
lake exe cache get
python check.py --input ../witnesses.tsv --jobs 2
~~~

The project pins Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. If you already have a Lake checkout with that mathlib revision and its compiled cache, use

~~~sh
python check.py --project /path/to/checkout --input /path/to/witnesses.tsv --jobs 2
~~~

The default is one Lean process. Running two processes checks independent batches concurrently. Generated sources, compiled modules, and logs go in `build-witnesses/`. The final audit is `build-witnesses/axioms.log`.

## What is checked

- `Verifier.lean` turns disjoint cycle lists into Mathlib permutations. It verifies their images, full cycle types including fixed points, the product on every sheet, and a reachability trace from sheet zero. It converts reachability into transitivity of the generated subgroup.
- `Enumeration.lean` enumerates sorted partitions of 32. It proves that the first two fixed-point counts and the length of the third partition satisfy one of eight possible triples.
- `Normalization.lean` starts from arbitrary multisets with the original branching, Riemann–Hurwitz, and non-Euclidean orbifold hypotheses. It proves every admissible triple with least common multiples 2 and 3 for its first two branches belongs to that enumeration.
- `generate.py` constructs cycle lists and reachability traces from the image tables. Lean checks each certificate, proves that its enumeration contains exactly the admissible passports, checks that all entries are distinct, and counts 874. The last theorem is `Zieve32.three_branch_degree32`.

The kernel checks the finite computations with `decide +kernel`. The audit allows only `propext`, `Classical.choice`, and `Quot.sound`. Higher degrees and other first or second orders remain outside this theorem.
