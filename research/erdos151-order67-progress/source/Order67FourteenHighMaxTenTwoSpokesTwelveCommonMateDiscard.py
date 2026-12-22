"""Discarded-low exclusion of the five exact common-mate profile-zero labels."""

from itertools import combinations
from typing import NamedTuple

from Order67TerminalScreen import vertices


W = (1 << 12) - 1
DAUGHTER, PEER = 12, 13
MARKS = (1 << DAUGHTER) | (1 << PEER)
ROOT = (1 << 5) - 1
LOWS = (7,) * 12
CASES = (
    (19, (0, 448, 448, 3584, 3584, 576, 38, 6, 6, 56, 24, 24), 6),
    (20, (0, 448, 448, 3584, 3584, 576, 38, 1030, 6, 56, 152, 24), 6),
    (21, (0, 448, 448, 3584, 3584, 576, 38, 1030, 2054, 56, 152, 280), 6),
    (52, (0, 416, 448, 3584, 3584, 578, 36, 1030, 2054, 56, 152, 280), 5),
    (64, (0, 416, 1600, 2432, 3584, 1538, 388, 74, 74, 52, 52, 24), 7),
)
FINGERPRINTS = frozenset((graph, LOWS) for _, graph, _ in CASES)


class Row(NamedTuple):
    support: int
    allowance: int
    entrants: int


def t_rows(adj, grade, source):
    """Full-width XII keeps the three old highs and chooses both daughters."""
    if grade[source] != 10 or adj[source].bit_count() != 3 or adj[source] & MARKS:
        raise ValueError(f"Unexpected grade-ten source {source}")
    old = adj[source]
    for i, j in combinations(vertices(W & ~(old | 1 << source)), 2):
        support_w = old | (1 << i) | (1 << j)
        support = support_w | MARKS
        if any(adj[v] & support for v in vertices(support)):
            continue
        crossings = tuple(
            (adj[v] & support).bit_count()
            for v in vertices(W & ~(support_w | 1 << source))
        )
        shortage = sum(max(0, 2 - count) for count in crossings)
        if shortage > 1:
            continue
        high_excess = sum(max(0, count - 2) for count in crossings)
        grade_w = sum(grade[v] for v in vertices(support_w))
        allowance = grade_w - 47 - high_excess
        if allowance >= 0:
            yield Row(support, allowance, support & ~old)


def overlap(source, row, receiver):
    """Every common choice is low-good in these labels and new at the chosen source."""
    return (
        not receiver.support & (1 << source)
        or (row.entrants & receiver.support).bit_count() <= 2 + receiver.allowance
    )


def supported(source, rows, other, partners):
    return tuple(
        row
        for row in rows
        if any(
            overlap(source, row, partner) and overlap(other, partner, row)
            for partner in partners
        )
    )


def pairings(entrants):
    first, *others = tuple(vertices(entrants))
    if len(others) != 3:
        raise ValueError("A full T row must introduce four highs")
    all_other = entrants ^ (1 << first)
    for partner in others:
        yield (1 << first) | (1 << partner), all_other ^ (1 << partner)


def compatible_pairing(source, pairs, receiver):
    """The two low-swap witnesses are distinct, with bare contacts to their source and entrants."""
    spent = sum(
        max(0, (receiver.support & (pair | 1 << source)).bit_count() - 2)
        for pair in pairs
    )
    return spent <= receiver.allowance


def incompatible_with_root(adj, source, pairs):
    """The witness is an old low at a and can neither be discarded nor retained."""
    (a_pair,) = (pair for pair in pairs if pair & (1 << DAUGHTER))
    known = a_pair | (1 << source)
    ordinary_misses = 0
    for v in vertices(known):
        ordinary_misses |= adj[v]
    if (ROOT & ~ordinary_misses).bit_count() > 1:
        return False
    return any((ROOT & adj[v]).bit_count() >= 2 for v in vertices(known & W & ~ROOT))


def verify_case(index, graph, source):
    if len(graph) != 12 or graph[0] != 0 or any(not 0 <= row <= W for row in graph):
        raise ValueError(f"{index}: expected one common mate")
    adj = (MARKS, *graph[1:], 1, 1)
    if any(
        row & (1 << i)
        or any(not adj[j] & (1 << i) or row & adj[j] for j in vertices(row))
        for i, row in enumerate(adj)
    ):
        raise ValueError(f"{index}: expected a triangle-free bare graph")
    grade = tuple(
        c + row.bit_count() for c, row in zip(LOWS + (8, 8), adj, strict=True)
    )
    if not all(b in (9, 10) for b in grade) or grade[0] != 9:
        raise ValueError(
            f"{index}: body of the proof requires only R, T and the two daughters"
        )
    # The rooted XI retains the common mate and six old lows. Grade 49 gives
    # zero allowance beyond the centered excess five and floor 74.
    if (
        not ROOT & adj[DAUGHTER]
        or any(adj[v] & ROOT for v in vertices(ROOT))
        or sum(grade[v] for v in vertices(ROOT)) != 49
    ):
        raise ValueError(f"{index}: unexpected rooted daughter support")

    observer = tuple(t_rows(adj, grade, 1))
    if index == 20:
        observer = supported(1, observer, 7, tuple(t_rows(adj, grade, 7)))
    center = supported(source, tuple(t_rows(adj, grade, source)), 1, observer)
    if not observer or len(center) != 1:
        raise ValueError(f"{index}: unexpected centered menus")

    excluded_by_observer = 0
    excluded_by_root = 0
    for pairs in pairings(center[0].entrants):
        if not any(compatible_pairing(source, pairs, row) for row in observer):
            excluded_by_observer += 1
        elif incompatible_with_root(adj, source, pairs):
            excluded_by_root += 1
        else:
            raise ValueError(f"{index}: surviving low-pair choice {pairs}")
    if (excluded_by_observer, excluded_by_root) != (1, 2):
        raise ValueError(f"{index}: expected one observer exit and two root exits")
    print(
        f"Profile zero label {index}: T{source}, one observer exit and two root exits"
    )


def main():
    for index, graph, source in CASES:
        verify_case(index, graph, source)
    print(f"Verified all {len(FINGERPRINTS)} common-mate discard cases")


if __name__ == "__main__":
    main()
