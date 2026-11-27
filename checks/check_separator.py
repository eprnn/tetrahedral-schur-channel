"""Check the integer inequality on the face used by the strict three-use proof."""
from collections import Counter
from tetra_saturated_lines import all_cubes, all_slices, moment_classes


def main():
    classes = moment_classes(all_cubes(all_slices()))
    gaps = Counter()
    for (ab, ac, bc, abc), count in classes.items():
        difference = 3 * abc - 2 * (ab + ac + bc) + 216
        if difference < 0:
            raise ValueError(f"Separating inequality fails for {(ab, ac, bc, abc)}")
        gaps[difference] += count
    if sum(gaps.values()) != 400:
        raise ValueError("Incomplete normalized cube enumeration")
    print(f"Separator values and multiplicities: {sorted(gaps.items())}")


if __name__ == "__main__":
    main()
