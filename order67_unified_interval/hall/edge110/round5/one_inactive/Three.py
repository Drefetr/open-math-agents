#!/usr/bin/env python3
"""Structural B=3 transfer at a=25, e=20. No coarse record is removed here."""
from hashlib import sha256
from itertools import product
from pathlib import Path
from runpy import run_path

OLD = Path(__file__).resolve().parents[2] / 'round4' / 'three_bare'
DIGESTS = {
    'Profiles.py': 'c87cb9fa355b602eccc6dc736ce3af7d2fd021ef6fe58665cc46aeb3553b06bb',
    'Five.md': '7bb0e16f5be5a9ec1fb4b82a11fd41664532f7d4d0d1149318f759400db6a548',
    'PureSix.md': 'b6e32cf7487f1385defc17096a53cc0bcea81448bf2169eab8fa0cbe6ce5927a',
    'Seven.md': '5bcfb03b573aaf8c088af33999d7b7a72f978ea0a415c16735d1b7a9c4d64c70',
    'Eight.md': '90e33ceb17619e811cf4c5a991ce733139a85ee8b7fca53e8febda61ca0d8d48',
}


def check_links():
    # Pad by isolates to seven. Bipartite links have an exact cut.
    # A shortest odd cycle is induced, of length five or seven.
    cycle = [(i, (i+1) % 5) for i in range(5)]
    masks = [{i for i in range(5) if m >> i & 1} for m in range(32)]
    masks = [s for s in masks if all(i not in s or j not in s for i, j in cycle)]
    links = [[(i, (i+1) % 7) for i in range(7)]]
    for s, t in product(masks, repeat=2):
        edges = cycle + [(5, i) for i in s] + [(6, i) for i in t]
        links.append(edges)
        if s.isdisjoint(t):
            links.append(edges + [(5, 6)])
    for edges in links:
        assert any(sum(bits[i] == bits[j] for i, j in edges) <= 1
                   for bits in product((0, 1), repeat=7))
    return len(links)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for name, digest in DIGESTS.items():
        assert sha256((OLD / name).read_bytes()).hexdigest() == digest
    links = check_links()
    for h in range(34, 42):
        for r in range(1, 42-h+1):
            assert 2*(8-3) > r         # the remaining lows must contain a triangle
            assert 3*8 > 2*(r+3)       # impossible by the triangle degree sum
    first, second = run_path(str(OLD / 'Profiles.py'))['compute']()
    assert first == [(99, 0, z, 27-2*z, 15+z, 0) for z in (0, 7, 8, 9, 10)]
    assert 2*(42-5)-5*(13-1) > 5 and 4+2*3 < 11
    assert second == [(99, 0, 0, 27, 15, 0)]
    cheap = second[0][3]
    assert (25*13 - 220 - 2*3) == 99
    assert 8*2 < 17
    union = (3*7 + 3*5)//2
    assert cheap-3-union >= 6
    assert 6*2 == 12 and 1+3+3*2 < 11
    assert 2*cheap > 2*25
    print(f"B=3: {links} link extensions, {len(first)} -> {len(second)} profiles,"
          f" cheap demand {2*cheap} > capacity 50")


if __name__ == '__main__':
    check()
