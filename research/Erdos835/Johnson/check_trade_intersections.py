"""Check compatible and obstructed triples of minimum real block trades on 30 points."""

from itertools import combinations, product


FULL = (1 << 30) - 1
MIDDLE_RANK = 15
SMALL_SUPPORT = 1 << MIDDLE_RANK


def extend_matching(local):
    used = len(local) * 2
    return tuple(local) + tuple((i, i + 1) for i in range(used, 30, 2))


def signed_transversals(matching):
    assert sorted(point for pair in matching for point in pair) == list(range(30))
    current = {0: 1}
    for first, second in matching:
        extended = {}
        for block, sign in current.items():
            extended[block | (1 << first)] = sign
            extended[block | (1 << second)] = -sign
        current = extended
    return current


def faces(block):
    remaining = block
    while remaining:
        bit = remaining & -remaining
        yield block ^ bit
        remaining ^= bit


def verify_steiner_trade(trade):
    positive = set()
    negative = set()
    assert len(trade) == SMALL_SUPPORT
    for block, sign in trade.items():
        assert block.bit_count() == MIDDLE_RANK and trade[FULL ^ block] == -sign
        current = positive if sign == 1 else negative
        current.update(faces(block))
    # Equality and both maximum possible cardinalities mean each occupied
    # face is covered by precisely one block of each sign.
    assert len(positive) == len(negative) == MIDDLE_RANK * SMALL_SUPPORT // 2
    assert positive == negative


def loop_count(first, second):
    adjacency = {v: set() for v in range(30)}
    for u, v in first + second:
        adjacency[u].add(v)
        adjacency[v].add(u)
    unseen = set(adjacency)
    components = 0
    while unseen:
        stack = [unseen.pop()]
        components += 1
        while stack:
            for v in adjacency[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    stack.append(v)
    return components


def run_case(local_matchings, expected_orbits, compatible):
    matchings = [extend_matching(local) for local in local_matchings]
    trades = [signed_transversals(matching) for matching in matchings]
    for trade in trades:
        verify_steiner_trade(trade)
    supports = [set(t) for t in trades]
    assert not set.intersection(*supports)
    relative = {}
    intersections = {}
    for i, j in combinations(range(3), 2):
        overlap = supports[i] & supports[j]
        intersections[i, j] = overlap
        assert len(overlap) == 2 * expected_orbits == 2 ** loop_count(matchings[i], matchings[j])
        signs = {trades[i][block] * trades[j][block] for block in overlap}
        assert len(signs) == 1
        relative[i, j] = signs.pop()
        for point in range(30):
            assert sum((block >> point) & 1 for block in overlap) * 2 == len(overlap)

    # These three constraints cover every repeated coupling because each
    # overlap was just checked to have a single relative sign.
    phases = [
        p for p in product((-1, 1), repeat=3)
        if all(p[i] * p[j] * sign == -1 for (i, j), sign in relative.items())
    ]
    assert bool(phases) == compatible
    union = set.union(*supports)
    representatives = [min(intersections[pair]) for pair in ((0, 1), (1, 2), (0, 2))]
    a, b, c = representatives
    perimeter = sum((x & ~y).bit_count() for x, y in ((a, b), (b, c), (c, a)))
    mixed = (a | b | c).bit_count() - (a & b & c).bit_count()
    assert perimeter == mixed and bool(perimeter % 2) == compatible
    if compatible:
        assert len(union) == 49_152
        phase = phases[0]
        for block in union:
            signed = [phase[i] * t[block] for i, t in enumerate(trades) if block in t]
            assert sorted(signed) == [-1, 1]
        # The pair-interrogation statistics include both extremes as well as
        # independence between different alternating components of the matchings.
        overlap = intersections[0, 1]
        point_pairs = {sum((block & mask) == mask for block in overlap)
                       for mask in ((1 << 0) | (1 << 3), (1 << 0) | (1 << 1), (1 << 0) | (1 << 4))}
        assert point_pairs == {0, len(overlap) // 4, len(overlap) // 2}
    else:
        assert len(union) == 73_728
    return len(union), perimeter


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all certificate checks are active.")
    four = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    six = [
        ((0, 1), (2, 3), (4, 5)),
        ((0, 2), (1, 4), (3, 5)),
        ((0, 3), (1, 5), (2, 4)),
    ]
    for name, local, repetitions, compatible in (
        ("compatible", four, 8192, True),
        ("obstructed", six, 4096, False),
    ):
        total, perimeter = run_case(local, repetitions, compatible)
        print(f"{name}: {total} blocks, {repetitions} antipodal couplings per pair, perimeter {perimeter}.")
