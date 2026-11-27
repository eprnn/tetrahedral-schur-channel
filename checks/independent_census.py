"""Enumerate saturated phase tables by extending cell prefixes.

This construction never joins slices and imports no other certificate. For
the moment calculation, all additions and products are Gaussian integers
with absolute components below 4096, exactly represented by Python complex.
"""

from collections import Counter
from itertools import product

VERTICES = range(4)
POINTS = tuple(product(VERTICES, repeat=3))
PHASES = (1, 1j, -1, -1j)
COLUMN_EXPONENTS = (
    (0, 0, 0, 0),
    (0, 0, 3, 1),
    (0, 1, 0, 3),
    (0, 3, 1, 0),
)
AXES = ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2))


def normalized_cubes():
    line_prefixes = [set() for _ in range(5)]
    for column in COLUMN_EXPONENTS:
        for shift in range(4):
            line = tuple((entry + shift) % 4 for entry in column)
            for length in range(1, 5):
                line_prefixes[length].add(line[:length])

    prior_cells = []
    for x, y, z in POINTS:
        prior_cells.append((
            tuple(16 * i + 4 * y + z for i in range(x)),
            tuple(16 * x + 4 * i + z for i in range(y)),
            tuple(16 * x + 4 * y + i for i in range(z)),
        ))

    def extend(prefix):
        cell = len(prefix)
        if cell == len(POINTS):
            yield prefix
            return
        for phase in VERTICES if cell else (0,):
            if all(tuple(prefix[i] for i in indices) + (phase,)
                   in line_prefixes[len(indices) + 1]
                   for indices in prior_cells[cell]):
                yield from extend(prefix + (phase,))

    return extend(())


def moment_terms():
    terms = {axes: [] for axes in AXES}
    for i, left in enumerate(POINTS):
        for j, right in enumerate(POINTS):
            axes = tuple(k for k in range(3) if left[k] != right[k])
            if axes:
                exponent = sum(COLUMN_EXPONENTS[right[k]][left[k]] for k in axes)
                terms[axes].append((i, j, PHASES[exponent % 4]))
    return tuple(terms[axes] for axes in AXES)


def main():
    terms = moment_terms()
    classes = Counter()
    for cube in normalized_cubes():
        slots = [PHASES[phase] for phase in cube]
        moments = tuple(
            sum(slots[i].conjugate() * entry * slots[j] for i, j, entry in row)
            for row in terms
        )
        assert all(m.imag == 0 and complex(m).real.is_integer() for m in moments)
        moments = tuple(int(m.real) for m in moments)
        assert moments[:3] == (96, 96, 96)
        assert 3 * moments[6] - 2 * sum(moments[3:6]) + 216 >= 0
        classes[moments[3:]] += 1

    assert classes == {
        (144, 144, 144, 216): 64,
        (192, 144, 144, 288): 48,
        (144, 192, 144, 288): 48,
        (144, 144, 192, 288): 48,
        (180, 180, 180, 288): 192,
    }
    print(f"Independent prefix census: {sum(classes.values())} cubes")
    print("Pair/triple moment class sizes:", sorted(classes.values()))


if __name__ == "__main__":
    main()
