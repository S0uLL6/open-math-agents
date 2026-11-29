"""Integer certificate for the distance-one and distance-two ordered-type relaxation at k=16."""

from itertools import permutations
from math import comb, lcm


COLORS = range(17)
TYPES = list(permutations(COLORS, 2))
INDEX = {pair: i for i, pair in enumerate(TYPES)}
REVERSE = [INDEX[j, i] for i, j in TYPES]
BASE_POPULATION = 570_284
SELECTED_STEPS = {1, 2, 3, 4}
COLOR_VOLUME = comb(30, 15) // 17

# Entries for identical, reversed, common coordinate, crossed coordinate, and disjoint types.
BASE_CELLS = {
    1: (0, 536_880, 0, 534_492, 532_106),
    2: (29_220_780, 22_176_090, 25_995_864, 22_473_522, 22_770_965),
}
# A correction for two types that belong to the same selected Hamilton cycle.
# Their orientations are equal (identical or distinct edges) or opposite (reverse or other).
CORRECTIONS = {1: (0, 14, 1, 0), 2: (721, 630, 0, 14)}
QUOTAS = {1: (0, 15, 14), 2: (735, 630, 644)}


def step(pair):
    return (pair[1] - pair[0]) % 17


def cycle(pair):
    length = min(step(pair), 17 - step(pair))
    return length if length in SELECTED_STEPS else 0


def population(pair):
    return BASE_POPULATION + (2 if cycle(pair) else 0)


def orbit(source, target):
    i, j = source
    a, b = target
    if source == target:
        return 0
    if source == (b, a):
        return 1
    if i == a or j == b:
        return 2
    if i == b or j == a:
        return 3
    return 4


def cell(radius, source, target):
    kind = orbit(source, target)
    value = BASE_CELLS[radius][kind]
    if cycle(source) and cycle(source) == cycle(target):
        if step(source) == step(target):
            correction = 0 if source == target else 1
        else:
            correction = 2 if kind == 1 else 3
        value += 2 * CORRECTIONS[radius][correction]
    return value


def color_fibers():
    return [
        [[i for i, pair in enumerate(TYPES) if pair[axis] == color] for color in COLORS]
        for axis in (0, 1)
    ]


def check_counts(populations, tables, fibers):
    assert sum(populations) == comb(30, 15)
    for axis in fibers:
        for fiber in axis:
            assert sum(populations[i] for i in fiber) == COLOR_VOLUME
    for i, source in enumerate(TYPES):
        assert populations[i] == populations[REVERSE[i]]
        for radius, table in tables.items():
            own, opposite, other = QUOTAS[radius]
            row = table[i]
            assert row[i] % 2 == row[REVERSE[i]] % 2 == 0
            assert sum(row) == populations[i] * comb(15, radius) ** 2
            for axis, color_fiber in enumerate(fibers):
                for color, fiber in enumerate(color_fiber):
                    quota = other
                    if color == source[axis]:
                        quota = own
                    elif color == source[1 - axis]:
                        quota = opposite
                    assert sum(row[j] for j in fiber) == populations[i] * quota
            for j, entry in enumerate(row):
                assert entry >= 0
                assert entry == table[j][i] == table[REVERSE[i]][REVERSE[j]]
        for j in range(len(TYPES)):
            # Distances 0,15 are the source and its complement. Distances 13,14
            # are the distance-2 and distance-1 entries with target type reversed.
            endpoints = populations[i] * ((i == j) + (i == REVERSE[j]))
            used = endpoints + sum(table[i][j] + table[i][REVERSE[j]] for table in tables.values())
            assert used <= populations[i] * populations[j]


def color_matrix(source, target):
    """Every column is a linear combination of coordinate-color indicators."""
    i, j = source
    a, b = target
    same = (i == a) + (j == b)
    crossed = (i == b) + (j == a)
    return -17 + 256 * same + 16 * crossed


def check_covariance(populations, tables, fibers):
    first = tables[1]
    second = tables[2]
    scale = lcm(*set(populations))
    min_margin = None
    for i, source in enumerate(TYPES):
        # This is row i of scale times 225D + 28T1 + 4T2 - T1 D^{-1} T1.
        gram = [
            scale * (225 * populations[i] * (i == j) + 28 * first[i][j] + 4 * second[i][j])
            for j in range(len(TYPES))
        ]
        for h, neighbors in enumerate(first[i]):
            weight = (scale // populations[h]) * neighbors
            if weight:
                for j, entry in enumerate(first[h]):
                    gram[j] -= weight * entry
        for axis in fibers:
            for fiber in axis:
                assert sum(gram[j] for j in fiber) == 0
        lifted = [
            4080 * entry + 250 * BASE_POPULATION * scale * color_matrix(source, target)
            for entry, target in zip(gram, TYPES)
        ]
        margin = lifted[i] - sum(abs(entry) for j, entry in enumerate(lifted) if j != i)
        min_margin = margin if min_margin is None else min(min_margin, margin)

    assert min_margin == 94_400_304_279_572_963_728_640
    normalizer = 4080 * BASE_POPULATION * scale
    assert min_margin > 249 * normalizer
    return min_margin, normalizer


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the certificate checks are enabled.")
    populations = [population(pair) for pair in TYPES]
    tables = {r: [[cell(r, u, v) for v in TYPES] for u in TYPES] for r in (1, 2)}
    fibers = color_fibers()
    check_counts(populations, tables, fibers)
    margin, normalizer = check_covariance(populations, tables, fibers)
    print(f"Verified both {len(TYPES)}-type tables. Minimum diagonal-dominance margin: {margin}/{normalizer}.")
