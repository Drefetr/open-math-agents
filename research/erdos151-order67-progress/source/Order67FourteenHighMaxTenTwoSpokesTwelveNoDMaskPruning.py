"""Exclude the 155 typed joint residues of the degree-five rooted census."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from typing import NamedTuple

from Order67FourteenHighMaxTenThreeIsolatesSixSpoke import pair_domains
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import receipt_records
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedDIncidence import (
    TwoIsolateIncidence,
    domains_for,
)
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import independent_masks


JOINT_LABEL_SHA256 = 'd8f5d8b100313be45bd73f9b902e68f528dae4c2391996426a9c6d4a5c7e4320'
EXPECTED = {'empty-pool': 129, 'empty-row': 20, 'paired-exit': 6}


class MaskRow(NamedTuple):
    allows: int
    requests: tuple[int, ...]


def row_masks(projection, source, row, masks, pool):
    allowed = sum(1 << i for i, mask in enumerate(masks)
                  if projection.copy_bound(source, row, mask, 1))
    requested = []
    if row.complete:
        origin = 1 << source
        requested.extend(pool(origin | (pair & projection.good)) for pair in row.pairs)
        requested.extend(pool(origin | (1 << v), row.support)
                         for v in projection.domination_targets(source, row))
    return MaskRow(allowed, tuple(sorted(set(requested))))


def prune(graph, label):
    adj, lows, domains, good, pure = domains_for(graph, label, d_branch=False)
    paired = pair_domains({v: tuple(sorted(rows)) for v, rows in domains.items()}, good)
    if not paired:
        return dict(result='paired-exit')
    projection = TwoIsolateIncidence(adj, lows, paired, good, pure)
    active_highs = sum(1 << v for v, low in enumerate(lows) if low)
    masks = tuple(mask for mask in independent_masks(adj, active_highs)
                  if 1 <= mask.bit_count() <= 5)

    @cache
    def pool(must, avoids=0):
        return sum(1 << i for i, mask in enumerate(masks)
                   if mask & must == must and not mask & avoids)

    pairs = projection.compulsory_pairs()
    required = tuple(pool((1 << a) | (1 << b)) for a, b in pairs)
    options = {v: tuple(row_masks(projection, v, row, masks, pool) for row in rows)
               for v, rows in projection.domains.items()}
    universe = (1 << len(masks)) - 1
    while True:
        for rows in options.values():
            possible = 0
            for row in rows:
                possible |= row.allows
            universe &= possible
        for pair, requested in zip(pairs, required, strict=True):
            if not requested & universe:
                return dict(result='empty-pool', pair=pair)
        remaining = {}
        for source, rows in options.items():
            remaining[source] = tuple(row for row in rows if all(
                requested & universe & row.allows for requested in (*required, *row.requests)
            ))
            if not remaining[source]:
                return dict(result='empty-row', source=source)
        if remaining == options:
            return dict(result='open', masks=universe.bit_count(),
                        menus={v: len(rows) for v, rows in remaining.items()})
        options = remaining


def replay(receipt):
    digest, seen, counts = sha256(), set(), Counter()
    for record in receipt_records(receipt):
        if record.get('joint') is not True:
            continue
        graph, label = tuple(record['graph']), tuple(record['label'])
        exact = json.dumps((graph, label), separators=(',', ':'))
        digest.update((exact + '\n').encode())
        key = canonical(graph, labels=label)
        if key in seen:
            continue
        seen.add(key)
        result = prune(graph, label)
        counts[result['result']] += 1
        print(json.dumps(dict(graph=graph, label=label, **result)), flush=True)
    if digest.hexdigest() != JOINT_LABEL_SHA256:
        raise ValueError(f'Unexpected directed survivor fingerprint: {digest.hexdigest()}')
    if dict(counts) != EXPECTED:
        raise ValueError(f'Unexpected degree-five mask census: {counts}')
    print(json.dumps(dict(counts=counts, joint_label_sha256=digest.hexdigest())), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt', type=Path)
    replay(parser.parse_args().receipt)
