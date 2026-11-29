"""Compare the first diagram under R(K3,H)=17 on printed page 17 to the Lean mask."""

import argparse
from itertools import combinations

import fitz


def find_diagram(page):
    """Read the first nine-dot vector diagram following the printed heading."""
    text_blocks = page.get_text("blocks")
    heading = next(block for block in text_blocks if "contains one of the graphs" in block[4])
    dots = []
    for drawing in page.get_drawings():
        if drawing["rect"].y0 <= heading[3]:
            continue
        if drawing["type"] == "f":
            box = drawing["rect"]
            dots.append((box.tl + box.br) / 2)
        elif drawing["type"] == "s":
            if len(dots) != 9:
                raise ValueError(f"Expected 9 vertex dots, found {len(dots)}")
            edges = set()
            for kind, first, last in drawing["items"]:
                if kind != "l":
                    raise ValueError("Expected an edge drawn as a line")
                endpoints = []
                for point in (first, last):
                    index = min(range(len(dots)), key=lambda i: abs(point - dots[i]))
                    if abs(point - dots[index]) >= 0.1:
                        raise ValueError("An edge endpoint did not match a vertex")
                    endpoints.append(index)
                edges.add(tuple(sorted(endpoints)))
            return edges
    raise ValueError("Did not find the diagram")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", help="Original PDF of DOI 10.37236/1345")
    args = parser.parse_args()

    mask = 2251801971660822
    expected = {(i, j) for i, j in combinations(range(9), 2) if (mask >> (i * 9 + j)) & 1}
    with fitz.open(args.paper) as document:
        actual = find_diagram(document[16])
    if actual != expected:
        raise ValueError(f"Edges differ: {sorted(actual ^ expected)}")
    print(f"Exact edge match on page 17: {sorted(actual)}")


if __name__ == "__main__":
    main()
