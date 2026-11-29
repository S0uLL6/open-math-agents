"""Verify the face coloring and the failure to glue two cliques of J(30,15)."""

from collections import deque
from itertools import combinations
from pathlib import Path


UNIVERSE = (1 << 30) - 1
COLORS = set(range(17))


def complement(block):
    return UNIVERSE ^ block


def adjacent(first, second):
    return (first ^ second).bit_count() == 2


def facets(block):
    return {block ^ (1 << point) for point in range(30) if block & (1 << point)}


def main_cliques():
    common_face = (1 << 14) - 1
    common_top = common_face | (1 << 14) | (1 << 15)
    star = [common_face | (1 << point) for point in range(14, 30)]
    top = [common_top ^ (1 << point) for point in (15, 14, *range(14))]
    return star, top


def all_neighbors(block):
    inside = [i for i in range(30) if block & (1 << i)]
    outside = [i for i in range(30) if not block & (1 << i)]
    return {block ^ (1 << i) ^ (1 << j) for i in inside for j in outside}


def check_faces(blocks):
    faces = sorted(set().union(*(facets(block) for block in blocks)))
    data = Path(__file__).with_name("edge_face_colors.txt").read_text().split()
    assert len(data) == len(faces) == 632
    face_color = dict(zip(faces, map(int, data)))
    assert all(face.bit_count() == 14 and color in COLORS for face, color in face_color.items())
    adjacent_pairs = 0
    for first, second in combinations(faces, 2):
        if adjacent(first, second):
            assert face_color[first] != face_color[second]
            adjacent_pairs += 1
    lists = {block: COLORS - {face_color[face] for face in facets(block)} for block in blocks}
    for block, pair in lists.items():
        assert len(pair) == 2 and pair == lists[complement(block)]
    return lists, adjacent_pairs


def check_single_clique(clique, orientation, lists):
    direct = dict(zip(clique, (u for u, _ in orientation)))
    direct.update((complement(block), v) for block, (_, v) in zip(clique, orientation))
    assert len(direct) == 32
    for block, color in direct.items():
        assert color != direct[complement(block)]
        assert {color, direct[complement(block)]} == lists[block]
    for first, second in combinations(direct, 2):
        if adjacent(first, second):
            assert direct[first] != direct[second]


def build_flag_graph(blocks, lists):
    neighbors = {(block, color): set() for block in blocks for color in lists[block]}

    def connect(first, second):
        neighbors[first].add(second)
        neighbors[second].add(first)

    for block in blocks:
        left, right = sorted(lists[block])
        connect((block, left), (block, right))
    for first, second in combinations(blocks, 2):
        if adjacent(first, second) or second == complement(first):
            for color in lists[first] & lists[second]:
                connect((first, color), (second, color))
    return neighbors


def is_bipartite(neighbors):
    side = {}
    for root in neighbors:
        if root in side:
            continue
        side[root] = False
        queue = deque([root])
        while queue:
            vertex = queue.popleft()
            for neighbor in neighbors[vertex]:
                if neighbor in side:
                    if side[vertex] == side[neighbor]:
                        return False
                else:
                    side[neighbor] = not side[vertex]
                    queue.append(neighbor)
    return True


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all certificate checks are active.")
    star, top = main_cliques()
    first, second, star_third = star[:3]
    top_third = top[2]
    assert top[:2] == [first, second]
    blocks = set(star) | set(top)
    assert len(blocks) == 30
    assert all_neighbors(first) & all_neighbors(second) == blocks - {first, second}
    blocks |= {complement(block) for block in blocks}
    assert len(blocks) == 60
    lists, adjacent_pairs = check_faces(blocks)

    tail = [(i, i + 1 if i < 15 else 4) for i in range(4, 16)]
    star_orientation = [(0, 1), (2, 3), (1, 2), (3, 0)] + tail
    top_orientation = [(0, 1), (3, 2), (1, 3), (2, 0)] + tail
    for clique, orientation in ((star, star_orientation), (top, top_orientation)):
        check_single_clique(clique, orientation, lists)
        local = set(clique) | {complement(block) for block in clique}
        assert is_bipartite(build_flag_graph(local, lists))

    flags = build_flag_graph(blocks, lists)
    cycle = [
        (first, 1), (star_third, 1), (star_third, 2), (second, 2),
        (second, 3), (top_third, 3), (top_third, 1),
    ]
    assert len(set(cycle)) == 7
    assert all(v in flags[u] for u, v in zip(cycle, cycle[1:] + cycle[:1]))
    assert not is_bipartite(flags)
    print(f"Verified 632 faces and all {adjacent_pairs} adjacent face pairs.")
    print("Both cliques lift separately. Their union contains the specified 7-cycle.")


if __name__ == "__main__":
    main()
