"""Reproduce the archived Round 11 census externally. No output is imported by Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
U = "order67_unified_interval"
C = U + "/critical_transfer"
T = U + "/simultaneous_selection/transition"
L = "order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30"
EXC = "order67_exclude45/residual11_exc.txt"
EXCHANGE = "order67_exchange45/exchange.cpp"
SEEDS = C + "/round3/Seeds.py"
ELEVEN = C + "/round11/Eleven.py"
ARCHIVE = "1a9cb153674c52b2dcffd1f548fa3be8e15a7915"
BASES = ("96ac27ea986b23e75eeb0a1afb66978af37bc26c", "5e293561975f2316af44f4aab2c2822dc96a08ac")
BUNDLE_HASH = "40f4d4383b309541c848a2dc6fa685e81a624d9d88e6b16fd5b5a3ccf8b0ff6b"
SEED_HASH = "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"
FILES = {
    EXCHANGE: "9176ba85ba3c9cdda986eec12ddf8948de68b9de4faea6f861c6ecd1d33ad2b8",
    EXC: "79a3940a54df6b9b96455d74e075d03688181db685a2401d76761e2e09d8ef6e",
    L + "/MaxLink.cpp": "18a562b47576592624f4d726ea003a99943abb0d71ce180932e3d3f95c160dbf",
    L + "/TenLinks.cpp": "c3a39f167e3abb25c98deeaf42787927dbad0c5d4ebe8d1dd9a0a8a5729de43b",
    L + "/TenPrice.py": "353062c864a9493e95eea874e345e91bf9d04143078cebc7a694286e763366a9",
    ELEVEN: "6bc83b5556d73901ac2682a6ddedad300c49e68ea2552194c2952add917fc8c8",
    SEEDS: "a99a34b5cfc482717e5229eb9c8c48c14a12efc35fecf70e1b891aba403bace4",
    T + "/No13.py": "bfc0beeae8c3267b5649c2bf636d8acd09a24bc2a5948bbf1967018f48317670",
    T + "/No14.py": "04512db8a2b5b8d03ca2d0e4749e2f11d1086b325244cf055615456273c298f4",
}
EXPECTED = """Boundary 14618999051441344 254 33 27
Boundary 8910291703110856 694 33 27
Eight and nine signatures [386, 2637]
Census 1001 boundary graphs 2
"""


def git(directory, *args):
    return sp.check_output(["git", "-C", directory, *args])


def extract(tmp):
    bare = tmp / "history.git"
    bundle = tmp / "Round17.bundle"
    bundle.write_bytes(git(ROOT, "show", f"HEAD:{U}/manuscript/Round17.bundle"))
    assert sha256(bundle.read_bytes()).hexdigest() == BUNDLE_HASH
    git(tmp, "init", "-q", "--bare", bare)
    source = git(ROOT, "rev-parse", "--path-format=absolute", "--git-path", "objects")
    (bare / "objects/info/alternates").write_bytes(source)
    for base in BASES:
        assert git(bare, "cat-file", "-t", base).strip() == b"commit"
    git(bare, "bundle", "verify", bundle)
    git(bare, "fetch", "-q", bundle, "HEAD")
    assert git(bare, "rev-parse", "FETCH_HEAD").decode().strip() == ARCHIVE
    for name, digest in FILES.items():
        blob = git(bare, "show", f"{ARCHIVE}:{name}")
        assert sha256(blob).hexdigest() == digest, name
        place = tmp / name
        place.parent.mkdir(parents=True, exist_ok=True)
        place.write_bytes(blob)


def census(tmp, geng, jobs, expected):
    exe = tmp / "exchange"
    sp.run(["g++", "-O3", "-march=native", "-std=c++17", tmp / EXCHANGE, "-o", exe],
           cwd=tmp, check=True)

    def shard(k):
        with sp.Popen([geng, "-q", "-k", "11", f"{k}/16"], stdout=sp.PIPE, cwd=tmp) as gen:
            out = sp.run([exe, "census"], stdin=gen.stdout, capture_output=True, cwd=tmp)
            gen.stdout.close()
            out.check_returncode()
            assert gen.wait() == 0
        total, success, swap, part, over, pack, left, trials, loads = map(int, out.stderr.split())
        codes = list(map(int, out.stdout.splitlines()))
        assert swap == part == over == pack == trials == loads == 0
        assert total == success + left and left == len(codes)
        return total, codes

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        parts = list(pool.map(shard, range(16)))
    count = sum(size for size, _ in parts)
    assert count == 138892304
    assert sorted(code for _, rows in parts for code in rows) == sorted(expected)
    print("Generated", count, "graphs and matched all", len(expected), "exceptions", flush=True)


def relaxed(tmp, expected):
    """Omit four preliminary screens in a separate copy. Keep pair and endpoint tests."""
    source = (tmp / SEEDS).read_text()
    edits = [
        ("if s < 0:", "if False:"),
        ("if d == 9 and bad:", "if False:"),
        (" and P.impossible(g, x, y):", " and False:"),
        (" or d == 8 and (len(N) > 3 or len(N - m) > 1)", ""),
    ]
    for old, new in edits:
        assert source.count(old) == 1, old
        source = source.replace(old, new)
    script = (tmp / SEEDS).with_name("Relaxed.py")
    script.write_text(source)
    sp.run([sys.executable, "-B", script, "relaxed"], cwd=tmp, check=True)
    assert (tmp / "relaxed").read_bytes() == expected
    print("Relaxed preliminary tests give identical seed bytes")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geng", help="nauty 2.8.9 geng executable for a fresh census")
    parser.add_argument("--relaxed", action="store_true", help="also compare relaxed local tests")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent census shards")
    args = parser.parse_args()
    start = monotonic()
    with TemporaryDirectory(prefix="failure65-") as folder:
        tmp = Path(folder).resolve()
        extract(tmp)
        rows = (tmp / EXC).read_bytes().splitlines()
        codes = [int(line.split()[1]) for line in rows]
        assert len(codes) == len(set(codes)) == 1001
        if args.geng:
            census(tmp, Path(args.geng).resolve(), args.jobs, codes)
        else:
            print("Using the archived exception list. Use --geng for fresh generation.")
        sp.run([sys.executable, "-B", SEEDS, "seeds"], cwd=tmp, check=True)
        data = (tmp / "seeds").read_bytes()
        assert sha256(data).hexdigest() == SEED_HASH
        assert [sum(r.startswith(d) for r in data.splitlines()) for d in [b"8 ", b"9 "]] == [393, 6198]
        print("Seed rows 393 + 6198", SEED_HASH)
        if args.relaxed:
            relaxed(tmp, data)
        result = sp.check_output([sys.executable, "-B", ELEVEN, "."], cwd=tmp, text=True)
        assert result == EXPECTED, result
        print(result, end="")
    print(f"Elapsed {monotonic()-start:.2f} s")


if __name__ == "__main__":
    main()
