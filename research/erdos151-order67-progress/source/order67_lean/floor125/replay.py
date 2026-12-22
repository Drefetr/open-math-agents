"""Exact, independent rescoring of the R14 and R15 rows. No projections.

The positional argument is a Git repository containing the Round 17 objects.
Generated files stay in a temporary directory unless --save-matched is given.
This checks *files*, not that any actual witness produces one of their rows.
"""
import argparse
from collections import defaultdict
from functools import cache
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

SNAPSHOT = "1a9cb153674c52b2dcffd1f548fa3be8e15a7915"
U = Path("order67_unified_interval")
R = U / "critical_transfer"
L = Path("order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30")
S = U / "simultaneous_selection/transition"
SOURCES = {
    R / "round3/Seeds.py": "a99a34b5cfc482717e5229eb9c8c48c14a12efc35fecf70e1b891aba403bace4",
    S / "No13.py": "bfc0beeae8c3267b5649c2bf636d8acd09a24bc2a5948bbf1967018f48317670",
    S / "No14.py": "04512db8a2b5b8d03ca2d0e4749e2f11d1086b325244cf055615456273c298f4",
    L / "TenPrice.py": "353062c864a9493e95eea874e345e91bf9d04143078cebc7a694286e763366a9",
    L / "TenLinks.cpp": "c3a39f167e3abb25c98deeaf42787927dbad0c5d4ebe8d1dd9a0a8a5729de43b",
    L / "MaxLink.cpp": "18a562b47576592624f4d726ea003a99943abb0d71ce180932e3d3f95c160dbf",
    U / "hall/Order67HallStreams.py": "cf0c98fab216cd46d42fdc344ccf7b337a00c8d856f1c847e4e31c6f61c4f904",
    R / "round5/Exterior.py": "9198058a40c6918790fd09cba69206b97557355472cc2b3ade184fd8f9883118",
    R / "round13/Match.cpp": "be17ba9e5e1179e3c8db362cb4f3eb2b654eb3f83540d5b5af0a09bc97ad13c1",
    R / "round14/Caps.py": "6f6ca6ee85c708bd5d636e822723a7f59066940d39517500d47cd8473769727b",
    R / "round14/Deficit.cpp": "3a3819394d3fc4a28422766d484b1ef99d0ff36621d45c2876144fd96c9e3a35",
    R / "round15/Joint.cpp": "a20d1366e9313872d2415db1da0a22b62b97ac11850eb81bf46ed57bc1200116",
    R / "round14/Price123.json": "0f12105f2b78691374194744daa1306c3c6aa069eea1196d45aae3e834f4a01f",
    R / "round15/Price0.json": "2e2452fac7d74c7d620282e4244de89e647c37df454b2680886638ff9ef2e817",
    R / "round15/Price-8.json": "c26d302fed05f0f21401c8145c50d873ae20e5bbcb832ff66d6619850901e9c3",
    R / "round15/Price12.json": "8017ecbcd8ce57e6f81720f1746b24442d36ff170239de1c064bf4ac5fb340ef",
}
MATCHED = {
    14: "275de215620b14b11fbef763d787073282efdcf2ad797e70546fb07f8110ef60",
    15: "e87012296442796a46909925b00f716aa73d1e5919842b9264e5e49a496907bb",
}
COUNTS = {14: [15377, 110042, 487979, 506137, 84], 15: [17264, 168482, 544290, 561200, 141]}
MINIMUM = {123: 26997180, 0: 13801760, -8: 8331130, 12: 10616302}


def digest(file, expected):
    with file.open("rb") as stream:
        assert file_digest(stream, "sha256").hexdigest() == expected, file


def run(*cmd, **kwargs):
    subprocess.run(cmd, check=True, **kwargs)


def extract(repo, tmp):
    for path, expected in SOURCES.items():
        out = tmp / path
        out.parent.mkdir(parents=True, exist_ok=True)
        with out.open("wb") as stream:
            run("git", "-C", repo, "show", f"{SNAPSHOT}:{path.as_posix()}", stdout=stream)
        digest(out, expected)
    run(sys.executable, "-B", tmp / R / "round14/Caps.py")


def compile_cpp(src, exe):
    run("g++", "-std=c++17", "-O3", "-march=native", src, "-o", exe)


def links(tmp, directory):
    if directory is None:
        directory = tmp
        run(sys.executable, "-B", tmp / R / "round3/Seeds.py", tmp / "seeds")
        text = (tmp / L / "TenLinks.cpp").read_text()
        assert text.count("n<=10") == 1
        src = tmp / L / "all.cpp"
        src.write_text(text.replace("n<=10", "n<=12"))
        compile_cpp(src, tmp / "all")
        with (tmp / "catalogue").open("wb") as out:
            run(tmp / "all", stdout=out)
    digest(directory / "seeds", "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a")
    digest(directory / "catalogue", "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c")
    for degree in range(10, 13):
        with (tmp / f"c{degree}").open("wb") as out, (directory / "catalogue").open("rb") as stream:
            for line in stream:
                if len(line.split()) == degree:
                    out.write(line)
    compile_cpp(tmp / R / "round13/Match.cpp", tmp / "match")
    return directory / "seeds"


def generate(tmp, n, seeds, matched):
    engine = {14: "Deficit.cpp", 15: "Joint.cpp"}[n]
    compile_cpp(tmp / R / f"round{n}" / engine, tmp / "gen")
    bound = str({14: 123, 15: 124}[n])
    raw = tmp / "raw"
    with (tmp / "small").open("wb") as out:
        run(tmp / "gen", "-", seeds, bound, stdout=out)
    shutil.copyfile(tmp / "small", raw)
    with raw.open("ab") as out:
        for degree in range(10, 13):
            run(tmp / "gen", tmp / f"c{degree}", tmp / "small", bound, stdout=out)
    (tmp / "small").unlink()
    with matched.open("wb") as out:
        run(tmp / "match", raw, stdout=out)
    return raw


def prices(tmp, n, mode):
    price = {}
    special = {(-1, 0, 0, 0), (-2, 0, 0, 1), (-3, 0, 0, 1)}
    if mode in (-8, 12):
        special.add((-4, mode, 0, 1))
    for row in json.loads((tmp / R / f"round{n}/Price{mode}.json").read_text()):
        a, b, h, r, v = row
        k = (a, b, h, r)
        assert all(type(z) is int for z in row) and k not in price
        if a < 0:
            assert k in special
        else:
            assert a <= 4 and 0 <= b <= 4 and 0 <= h < 2**20
            assert (r == 0 and a < b) or (1 <= r <= 9 and v >= 0)
        price[k] = v
    assert special <= price.keys()
    A, B, C = price[-1, 0, 0, 0], price[-2, 0, 0, 1], price[-3, 0, 0, 1]
    P = price.get((-4, mode, 0, 1), 0)
    assert C >= 0 and P >= 0 and (n == 15 or B >= 0)
    correction = (6 * C if mode == 0 else mode * P)
    floor = 27*A - (30 if n == 14 else 32)*B + correction
    assert floor == MINIMUM[mode] > 0
    print("mode", mode, "A B C P", A, B, C, P, "minimum", floor)
    base = [A - a*B - (24+3*a)*C + ((mode > 0)-(mode < 0))*P*(a == 0) for a in range(5)]

    def cost(a, b, h, p, supply, demand):
        v = p*C
        if a != b:
            v += (1 if a < b else -1) * price.get((min(a, b), max(a, b), h, 0), 0)
        v += sum(price.get((a, b, h, k), 0) for k in range(1, supply+1))
        v -= sum(price.get((b, a, h, k), 0) for k in range(1, demand+1))
        return v

    return base, cost, B


def require_modes(n, modes):
    assert set(modes) == ({123} if n == 14 else {0, -8, 12})


def joint_fixture(matched):
    """Reconstruct matched R15 row 51 (one-based). At degree 8 every position
    is a start and supply is zero. The fixture uses only the link and weights,
    not a putative completion of that link to a witness.
    """
    g = (40, 112, 192, 17, 138, 131, 6, 52)
    w = (0, 3, 1, 0, 2, 1, 2, 3)
    I = range(8)

    def close(z):
        while True:
            nxt = z | sum(1 << i for i in I if (g[i] & z).bit_count() >= w[i])
            if nxt == z:
                return z
            z = nxt

    def cost(z):
        lost = [i for i in I if (z >> i) & 1]
        internal = sum((g[i] & z).bit_count() for i in lost)
        assert internal % 2 == 0
        return 8 + sum(7 + w[i] for i in lost) - internal // 2

    starts = [close(1 << i) for i in I]
    assert max(map(cost, starts)) <= 124 - 65
    tokens = []
    for y in I:
        h = sum(16**w[i] for i in I if (g[y] >> i) & 1)
        losses = [z & g[y] for z in starts if cost(close(z | (1 << y))) > 124 - 65]
        assert g[y].bit_count() <= 3
        need = {u for u in range(256) if any(u & ~s == 0 for s in losses)}
        if y == 1:
            # 16 and 64 occur separately but never together. Replacing the
            # pair 96 by 80 preserves the count yet breaks subset inclusion.
            assert losses == [32, 96, 48] and need == {0, 16, 32, 48, 64, 96}
            changed = (need - {96}) | {80}
            assert len(changed) == len(need) and not need <= changed
        tokens.append(100*((w[y] << 20) + h) + len(need))
    with matched.open("rb") as stream:
        for _ in range(51):
            line = next(stream)
    assert list(map(int, line.split())) == [8, *sorted(tokens)]


def supported(token, bids):
    a, b, h, supply, demand = token
    return any(s >= demand and r <= supply for s, r in bids.get((b, a, h), ()))


def audit_pruning(raw, matched, bids):
    """Independently check that precisely three prunes produce the final set.

    The matched rows support one another, hence persist. All other rows with
    the same set of tokens lacking support there live or die together. While
    such a group lives, use every token in any of its rows as a possible
    reverse offer. Equality of the two sets is checked after deduplication.
    """
    with matched.open("rb") as stream:
        present = dict.fromkeys(stream, False)

    @cache
    def decode(a, x):
        b, h = divmod(x//100, 2**20)
        supply, demand = divmod(x % 100, 10)
        return a, b, h, supply, demand

    @cache
    def unpaid(token):
        return not supported(token, bids)

    groups = defaultdict(set)
    with raw.open("rb") as stream:
        for line in stream:
            if line in present:
                present[line] = True
                continue
            d, *xs = map(int, line.split())
            assert 8 <= d <= 12 and d == len(xs)
            tokens = [decode(d-8, x) for x in xs]
            due = frozenset(t for t in tokens if unpaid(t))
            assert due
            groups[due].update(tokens)
    assert all(present.values())
    del present
    sizes = [len(groups)]
    for _ in range(3):
        available = defaultdict(set)
        for tokens in groups.values():
            for a, b, h, s, r in tokens:
                available[a, b, h].add((s, r))
        groups = {due: tokens for due, tokens in groups.items()
                  if all(supported(t, available) for t in due)}
        assert len(groups) < sizes[-1]
        sizes.append(len(groups))
    assert not groups
    print("unresolved groups after 0,1,2,3 prunes", sizes)


def check(tmp, n, matched, raw=None):
    digest(matched, MATCHED[n])
    if n == 15:
        joint_fixture(matched)
    modes = (123,) if n == 14 else (0, -8, 12)
    require_modes(n, modes)
    tables = [prices(tmp, n, m) for m in modes]
    bids = defaultdict(set)

    @cache
    def token(a, x):
        # R13 packing. R15 counts subsets at p <= 3, not just singletons.
        assert x >= 0
        packed, suffix = divmod(x, 100)
        b, h = divmod(packed, 2**20)
        supply, demand = divmod(suffix, 10)
        p = sum((h >> (4*j)) & 15 for j in range(5))
        assert b <= 4 and 2 <= p <= 4 + min(a, b)
        assert max(supply, demand) <= (2**p if n == 15 and p <= 3 else 1+p)
        bids[a, b, h].add((supply, demand))
        return (p, *(cost(a, b, h, p, supply, demand) for _, cost, _ in tables))

    counts = [0]*5
    maxima = [[None]*5 for _ in modes]
    previous = ()
    with matched.open("rb") as stream:
        for line in stream:
            row = tuple(map(int, line.split()))
            assert row > previous
            previous = row
            d, *xs = row
            assert 8 <= d <= 12 and len(xs) == d and xs == sorted(xs)
            a = d-8
            counts[a] += 1
            total, *scores = map(sum, zip(*(token(a, x) for x in xs)))
            assert total % 2 == 0
            for i, score in enumerate(scores):
                score += tables[i][0][a]
                assert score <= 0
                if maxima[i][a] is None or score > maxima[i][a]:
                    maxima[i][a] = score
    assert counts == COUNTS[n]
    for (a, b, h), offers in bids.items():
        for supply, demand in offers:
            assert supported((a, b, h, supply, demand), bids)
    print("R", n, "counts", counts, "total", sum(counts))
    for mode, best, (_, _, B) in zip(modes, maxima, tables):
        print("mode", mode, "degree maxima", best)
        assert max(best) == -100
        # Mutation of the B sign on the same rows violates nonpositivity.
        assert max(v + 2*a*B for a, v in enumerate(best)) > 0
    token.cache_clear()
    if raw is not None:
        audit_pruning(raw, matched, bids)


def negative_tests():
    for missing in (-8, 12):
        try:
            require_modes(15, {0, -8, 12} - {missing})
        except AssertionError:
            continue
        raise RuntimeError("accepted missing light branch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", type=Path)
    cache_group = parser.add_mutually_exclusive_group()
    cache_group.add_argument("--links", type=Path, help="directory containing seeds and catalogue")
    cache_group.add_argument("--matched", type=Path, help="directory containing matched14 and matched15")
    parser.add_argument("--save-matched", type=Path, help="fresh directory to retain matched14 and matched15")
    args = parser.parse_args()
    os.environ["LC_ALL"] = "C"
    negative_tests()
    with TemporaryDirectory(prefix="floor125-") as name:
        tmp = Path(name)
        extract(args.history, tmp)
        if args.matched is None:
            seeds = links(tmp, args.links)
        if args.save_matched:
            args.save_matched.mkdir()
        for n in (14, 15):
            matched = (args.matched or tmp) / f"matched{n}"
            raw = generate(tmp, n, seeds, matched) if args.matched is None else None
            check(tmp, n, matched, raw)
            if raw is not None:
                raw.unlink()
            if args.save_matched:
                shutil.copyfile(matched, args.save_matched / matched.name)
    print("Both catalogues and all four scores checked. Mutation tests passed.")


if __name__ == "__main__":
    main()
