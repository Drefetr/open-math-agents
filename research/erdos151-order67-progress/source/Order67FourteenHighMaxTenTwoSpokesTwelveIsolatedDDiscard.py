"""Discarded-low screen for rooted D-XII at two isolated marks and alpha twelve.

The input is an exact bare high graph on twelve nonmarks followed by the two
isolates. Nonmark 6 has type (10, 6). Its prescribed full XII chooses the six
nonmarks 0 through 5 and both isolates. Graphs and spoke labels use the order
and roles of the D-XII geometry census. Every low mask used in the screen is a
lower bound on one actual bare neighborhood.
"""

from functools import cache

from Order67FourteenHighMaxTenElevenEightSpokes import possible_append
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import rows_for
from Order67TerminalScreen import vertices


ROOT = 6
ISOLATES = (12, 13)
MARKS = (1 << 12) | (1 << 13)
ROOT_SUPPORT = 63 | MARKS
LOW_GOOD_TYPES = {(8, 8), (9, 7), (10, 6)}
NO_APPEND_TYPES = {(9, 7), (10, 6)}


@cache
def _pairings(entrants):
    if not entrants:
        return ((),)
    first = entrants & -entrants
    return tuple(
        (first | (1 << v), *rest)
        for v in vertices(entrants ^ first)
        for rest in _pairings(entrants ^ first ^ (1 << v))
    )


def _known_types(shape, lows):
    good = no_append = 0
    for v, (h, c) in enumerate(zip(shape.degrees, lows, strict=True)):
        if h + c < 8:
            continue
        kind = (h + c, c)
        if kind in LOW_GOOD_TYPES or not possible_append(shape, v, lows):
            good |= 1 << v
        if kind in NO_APPEND_TYPES or not possible_append(shape, v, lows, high=True):
            no_append |= 1 << v
    return good, no_append


def _common_lows(adj, good, no_append):
    # The two-isolate no-T proof supplies their purity and their common bare
    # lows with one another and with every low-good nonmark. Purity alone
    # would not rule out independent appends at an isolate.
    pure = no_append | MARKS
    claims = {}
    for x in vertices(good):
        targets = (good if MARKS & (1 << x) else MARKS) & ~(1 << x)
        if no_append & (1 << x):
            for y in vertices(good & ~(targets | (1 << x) | adj[x])):
                if all(
                    not adj[y] & (1 << z)
                    and (pure & ((1 << y) | (1 << z)) or adj[y] & adj[z])
                    for z in vertices(adj[x])
                ):
                    # Purity or a common bare neighbor proves each ordinary
                    # miss. Therefore y must meet an old low of x.
                    targets |= 1 << y
        claims[x] = targets
    return claims


def _blocked_highs(adj, mask):
    neighbors = 0
    for v in vertices(mask):
        neighbors |= adj[v]
    return neighbors


def _mask_cost(adj, source, row, masks):
    cost = 0
    retained = []
    for mask in masks:
        hits = (mask & row.support).bit_count()
        cost += max(0, hits - 2)
        if source >= 0 and row.full_growth and mask & (1 << source):
            entrants = row.support & ~adj[source]
            # A low incident to the source is old. If it cannot meet two
            # entrants, this complete row must retain it.
            if (entrants & ~_blocked_highs(adj, mask)).bit_count() < 2:
                if hits:
                    return row.low_excess + 1
                retained.append(mask)
    if retained:
        touched = 0
        for mask in retained:
            touched |= mask
        for v in vertices(touched & ~(row.support | (1 << source))):
            crossing = (row.support & adj[v]).bit_count()
            added = sum(bool(mask & (1 << v)) for mask in retained)
            cost += max(0, crossing + added - 2) - max(0, crossing - 2)
    return cost


def _discard_masks(adj, good, common, source, row):
    if not row.full_growth:
        yield ()
        return
    # A selected compulsory partner is a low-good entrant, so its own slot
    # already witnesses the pair. An omitted partner with two high crossings
    # forces a discard when the source row has zero low allowance.
    forced = ()
    if row.low_excess == 0:
        forced = tuple(
            v
            for v in vertices(common.get(source, 0) & ~row.support)
            if (adj[v] & row.support).bit_count() >= 2
        )
    for pairs in _pairings(row.support & ~adj[source]):
        masks = [(1 << source) | (pair & good) for pair in pairs]
        if any(_blocked_highs(adj, mask) & mask for mask in masks):
            continue
        targets = tuple(
            (v, tuple(i for i, pair in enumerate(pairs) if not pair & adj[v]))
            for v in forced
        )
        if any(not slots for _, slots in targets):
            continue

        def assign(index):
            if index == len(targets):
                if _mask_cost(adj, source, row, masks) <= row.low_excess:
                    yield tuple(masks)
                return
            v, slots = targets[index]
            for slot in slots:
                previous = masks[slot]
                joined = previous | (1 << v)
                if joined.bit_count() <= 5 and not _blocked_highs(adj, joined) & joined:
                    masks[slot] = joined
                    yield from assign(index + 1)
                    masks[slot] = previous

        yield from assign(0)


def _refine_from_source(adj, good, common, domains, source):
    recipients = {v: set() for v in domains if v != source}
    own = []
    for row in domains[source]:
        live = False
        for masks in set(_discard_masks(adj, good, common, source, row)):
            compatible = {}
            for v, menu in domains.items():
                if v == source:
                    continue
                options = (
                    tuple(
                        candidate
                        for candidate in menu
                        if _mask_cost(adj, v, candidate, masks) <= candidate.low_excess
                    )
                    if masks
                    else menu
                )
                if not options:
                    break
                compatible[v] = options
            else:
                live = True
                for v, options in compatible.items():
                    recipients[v].update(options)
        if live:
            own.append(row)
    if not own:
        return None
    return {
        v: tuple(row for row in menu if row in recipients[v])
        if v != source
        else tuple(own)
        for v, menu in domains.items()
    }


def surviving_rows(graph, lows):
    """Return necessary receiving-row menus or ``None`` for an exclusion.

    ``graph`` contains the twelve nonmarks' adjacency masks and ``lows``
    their exact spoke counts. The two isolated marks are appended internally.
    A nonempty answer is a candidate for a stronger incidence check.
    """
    graph, lows = tuple(graph), tuple(lows)
    if (
        len(graph) != 12
        or len(lows) != 12
        or lows[ROOT] != 6
        or graph[ROOT].bit_count() != 4
    ):
        raise ValueError("Expected twelve nonmarks with a (10, 6) root at 6")
    if any(
        c > 7 or (c == 7 and adj.bit_count() == 3)
        for adj, c in zip(graph, lows, strict=True)
    ):
        raise ValueError("Expected exactly the two isolated marks and no (10, 7)")

    adj, spokes = (*graph, 0, 0), (*lows, 8, 8)
    shape = HighProjection(adj, 12, isolate_count=0, upper_lows=spokes)
    try:
        sums = shape.sums(spokes)
        good, no_append = _known_types(shape, spokes)
        common = _common_lows(adj, good, no_append)
        grades = tuple(h + c for h, c in zip(shape.degrees, spokes, strict=True))
        # The upper independent-set menu and all ninth and tenth centers
        # suffice for this screen. Smaller nonmark centers are optional.
        centers = (
            ROOT,
            *(v for v in range(12) if v != ROOT and grades[v] >= 9),
            *ISOLATES,
            -1,
        )
        domains = {}
        for v in centers:
            rows = rows_for(shape, v, spokes, sums)
            if v == ROOT:
                rows = tuple(
                    row
                    for row in rows
                    if row.order == 12 and row.support == ROOT_SUPPORT
                )
            # Each chosen low-good nonmark meets a low of each isolate, and
            # at least one low meets both. Hence p + 1 <= 8 + low_excess.
            domains[v] = tuple(
                row
                for row in rows
                if row.support & MARKS != MARKS
                or (row.support & good & ~MARKS).bit_count() <= 7 + row.low_excess
            )
        if not all(domains.values()):
            return None
        sources = tuple(
            v
            for v, rows in domains.items()
            if v >= 0 and any(row.full_growth for row in rows)
        )
        while True:
            previous = domains
            for v in sources:
                domains = _refine_from_source(adj, good, common, domains, v)
                if domains is None:
                    return None
            if previous == domains:
                return domains
    finally:
        HighProjection.patterns.cache_clear()


def replay(labels, *, expected_survivors=None):
    """Check an iterable of ``(graph, lows)`` labels and return its survivors."""
    checked = 0
    remaining = set()
    for graph, lows in labels:
        fingerprint = tuple(graph), tuple(lows)
        checked += 1
        if surviving_rows(*fingerprint) is not None:
            remaining.add(fingerprint)
    survivors = frozenset(remaining)
    if expected_survivors is not None:
        expected = frozenset(
            (tuple(graph), tuple(lows)) for graph, lows in expected_survivors
        )
        if survivors != expected:
            raise ValueError(
                f"Unexpected discarded-low survivor fingerprints: {survivors ^ expected}"
            )
    return checked, survivors
