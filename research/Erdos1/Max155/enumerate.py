"""Reproduce the finite search for the open maximum-155 step of Erdős #1."""

from dataclasses import dataclass, field

# Lower bound for the maximum of each remaining subset of a nine-element,
# sum-distinct subset of [1,155], certified in the neighboring 155/151 proof.
MINIMUM = (0, 2, 25, 44, 74, 100, 120, 134, 143)
ORIGIN = 1450
EMPTY = (1 << (2 * ORIGIN + 1)) - 1 - (1 << ORIGIN)


def insert(mask, number):
    return mask & (mask << number) & (mask >> number)


@dataclass
class Census:
    nodes: list[int] = field(default_factory=lambda: [0] * 9)
    solutions: int = 0
    minimum: tuple[int, ...] = MINIMUM

    def visit(self, remaining, upper, mask):
        self.nodes[remaining] += 1
        lower = self.minimum[remaining]
        if upper <= lower:
            return
        options = (mask >> ORIGIN) & ((1 << upper) - (1 << lower))
        if remaining == 1:
            self.solutions += options.bit_count()
            return
        while options:
            choice = options & -options
            number = choice.bit_length() - 1
            options -= choice
            self.visit(remaining - 1, number, insert(mask, number))


if __name__ == '__main__':
    print('second  visited depth 7..1                     surviving sets')
    for second in range(MINIMUM[8], 151):
        census = Census()
        census.visit(7, second, insert(insert(EMPTY, 155), second))
        print(second, census.nodes[7:0:-1], census.solutions, flush=True)
        assert census.solutions == 0
