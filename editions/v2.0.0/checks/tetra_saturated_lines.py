"""Exhaustive mod-four certificate for saturated tetrahedral phase cubes.

Exponent k represents i**k. The four columns of I+A are the maximizing
phase rays. After fixing the origin to 1, all cube entries are fourth
roots, since each entry connects to the origin by axis lines, each of
which has fourth-root ratios. No assumption on the original common phase
is needed.

Run with python3. The search joins compatible two-dimensional slices,
then independently constructs every product of a line and a legal slice.
The irreducible cubes refute the proposed factorization. Exact tensor
moments certify a linear inequality shared by all the cubes.
"""

from collections import Counter, defaultdict
from itertools import product


SIDE = range(4)
POINTS = tuple(product(SIDE, repeat=3))
RAY_ROWS = (
    (0, 0, 0, 0),
    (0, 0, 1, 3),
    (0, 3, 0, 1),
    (0, 1, 3, 0),
)
RAYS = tuple(zip(*RAY_ROWS))
LINES = {
    tuple((entry + shift) % 4 for entry in ray)
    for ray, shift in product(RAYS, SIDE)
}


def legal_slice(entries):
    return all(entries[4*i:4*i+4] in LINES for i in SIDE) and all(
        entries[j::4] in LINES for j in SIDE
    )


def all_slices():
    return {
        tuple(entry for row in rows for entry in row)
        for rows in product(sorted(LINES), repeat=4)
        if all(column in LINES for column in zip(*rows))
    }


def all_cubes(slices):
    endings = defaultdict(set)
    for line in LINES:
        endings[line[:3]].add(line[3])
    assert all(len(last) == 1 for last in endings.values())
    normalized_slices = sorted(first for first in slices if first[0] == 0)
    complete = set()
    for first in normalized_slices:
        for second, third in product(slices, repeat=2):
            prefixes = tuple(zip(first, second, third))
            if any(prefix not in endings for prefix in prefixes):
                continue
            fourth = tuple(next(iter(endings[prefix])) for prefix in prefixes)
            if fourth in slices:
                complete.add(first + second + third + fourth)
    return complete


def axis_lines(cube):
    entries = dict(zip(POINTS, cube))
    for axis in range(3):
        for first, second in product(SIDE, repeat=2):
            points = ((k, first, second) if axis == 0 else
                      (first, k, second) if axis == 1 else
                      (first, second, k) for k in SIDE)
            yield tuple(entries[point] for point in points)


def factor_products(slices):
    """Construct each set of products with the singleton on the given axis."""
    configurations = []
    for axis in range(3):
        other = [index for index in range(3) if index != axis]
        configurations.append({
            tuple((line[point[axis]] + block[4*point[other[0]] + point[other[1]]]) % 4
                  for point in POINTS)
            for line, block in product(LINES, slices)
            if line[0] == 0 and block[0] == 0
        })
    return configurations


def moment_terms(axes):
    """Gaussian-integer entries of the tensor of A on axes, identity elsewhere."""
    terms = []
    for i, x in enumerate(POINTS):
        for j, y in enumerate(POINTS):
            if any((x[axis] == y[axis]) == (axis in axes) for axis in range(3)):
                continue
            phase = sum(RAY_ROWS[x[axis]][y[axis]] for axis in axes) % 4
            terms.append((i, j, phase))
    return terms


def raw_moment(cube, terms):
    powers = (1, 0, -1, 0)
    total = [0] * 4
    for i, j, phase in terms:
        total[(cube[j] - cube[i] + phase) % 4] += 1
    assert total[1] == total[3]
    return sum(a*b for a, b in zip(powers, total))


def moment_classes(cubes):
    axes = ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2))
    operators = [moment_terms(mask) for mask in axes]
    classes = Counter()
    for cube in cubes:
        singles_and_others = tuple(raw_moment(cube, operator) for operator in operators)
        assert singles_and_others[:3] == (96, 96, 96)
        classes[singles_and_others[3:]] += 1
    return classes


def main():
    assert len(LINES) == 16
    slices = all_slices()
    assert len(slices) == 112
    assert sum(entries[0] == 0 for entries in slices) == 28
    assert all(legal_slice(entries) for entries in slices)
    cubes = all_cubes(slices)
    assert all(cube[0] == 0 and all(line in LINES for line in axis_lines(cube))
               for cube in cubes)

    factored = factor_products(slices)
    mask_counts = Counter(tuple(axis for axis, group in enumerate(factored) if cube in group)
                          for cube in cubes)
    print(f"Allowed lines: {len(LINES)}; slices: {len(slices)}; normalized slices: 28")
    print(f"Normalized cubes: {len(cubes)}")
    print(f"Singleton axes for each factor class: {dict(sorted(mask_counts.items()))}")
    assert set.union(*factored) <= cubes
    assert mask_counts == {(): 192, (0, 1, 2): 64, (0,): 48, (1,): 48, (2,): 48}
    counterexample = min(cubes - set.union(*factored))
    print(f"First irreducible cube: {tuple(counterexample[i:i+16] for i in range(0, 64, 16))}")
    classes = moment_classes(cubes)
    assert classes == {
        (144, 144, 144, 216): 64,
        (144, 144, 192, 288): 48,
        (144, 192, 144, 288): 48,
        (192, 144, 144, 288): 48,
        (180, 180, 180, 288): 192,
    }
    print("Exact Gaussian-integer moments (AB, AC, BC, ABC):")
    for (ab, ac, bc, abc), count in sorted(classes.items()):
        centered_twice = 2*abc - 3*(ab+ac+bc) + 864
        print(f"  {(ab, ac, bc, abc)}: {count}; twice centered raw moment {centered_twice}")
        # These are the numerators of C + (5/(4 sqrt(3)))*(p_ij-q^2),
        # with common positive denominator 3072 sqrt(3).
        assert all(centered_twice + 5*(pair - 144) >= 0 for pair in (ab, ac, bc))
    print("All saturated cubes satisfy the centered-moment inequality for every pair.")


if __name__ == "__main__":
    main()
