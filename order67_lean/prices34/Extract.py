"""Reproduce only the repaired H34 prices, projected maps and Lean literals."""
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")
HERE = Path(__file__).resolve().parent
INTERVAL = HERE.parents[1] / "order67_unified_interval"
NS = "Erdos151.Order67.Prices34"
EQ = "A I M Y D e u x T S".split()
GE = "upper B rankcost rank strict slack".split()
BAD = {"inc", "inc2"}
SCALE = 10**11
MASS = 13000
CHUNK = 32
SIZES = [38, 8, 8, 6, 4, 1, 13, 33, 6, 5, 3, 15]
KEYS = ([(18, 0, w) for w in range(1366, 1387, 4)] + [(18, 5, 0)] +
        [(20, 0, w) for w in range(1368, 1381, 4)] + [(22, 0, 0)])


def check_sources():
    for line in (HERE/"sources.sha256").read_text().splitlines():
        digest, name = line.split()
        assert sha256((INTERVAL/name).read_bytes()).hexdigest() == digest, name


def reject_collision(model):
    rows, rhs, labels, _ = model
    assert BAD.isdisjoint(rhs) and BAD.isdisjoint(labels), "collision row"
    assert all(BAD.isdisjoint(col) for _, col in rows), "collision coefficient"


def dimensions(cell):
    e, c, d, x = cell
    m = int(c != 0)
    assert c == 5*m and d >= e+c
    v = 594-d-(d-e-c)+26*m-c
    t = v+18*(34-m)+2*x
    w = t-(t-264-e-2*c) % 4
    return w, v


def key(cell):
    e, c = cell[:2]
    w, _ = dimensions(cell)
    return (e, c, 0 if c or e == 22 else max(w, 1366 if e == 18 else 1368))


def partition(masks, groups):
    assert len(masks) == len({r[:3] for r in masks}) == 210
    assert all(0 <= v < 2**128 for *_, v in masks)
    cells = [(*k, x) for *k, v in masks for x in range(128) if v >> x & 1]
    assert len(set(cells)) == len(cells) == 140
    assert [k for k, _ in groups] == KEYS
    assert [len(g) for _, g in groups] == SIZES
    seen = []
    for k, group in groups:
        for t in group:
            h, a, E, d, e, j, c, u, m, s, f, g, z, ai, am, ii, im, mm, x = t
            assert (h, a, E, j, u, m, s, f, g, z, ai, am, ii, im, mm) == (
                34, 33, e, 1, d-e-c, c//5, 0, c//5, 0, 0, 0, c, 0, 0, 0)
            cell = (e, c, d, x)
            assert key(cell) == k
            seen.append(cell)
    assert Counter(seen) == Counter(cells)
    return cells


def encode(entries):
    # A large coefficient can occupy several words of the same index.
    code = 0
    count = 0
    for i, x in entries:
        assert 0 <= i < 1024 and type(x) is int and x
        while x:
            y = max(1-2**20, min(x, 2**20-1))
            code |= ((y+2**20)*1024+i) << (32*count)
            x -= y
            count += 1
    assert count <= 26
    seen = Counter()
    z = code
    while z:
        seen[z % 1024] += z//1024 % 2**22 - 2**20
        z //= 2**32
    assert dict(seen) == dict(entries)
    return code


def pack(chunk):
    data = 0
    for code in reversed(chunk):
        size = (code.bit_length()+31)//32
        data = ((data << (32*size))+code)*32+size
    z = data
    for code in chunk:
        z, actual = divmod(z//32, 1 << (32*(z % 32)))
        assert actual == code
    assert z == 0
    return data


def module(name, codes, worst):
    a = f"price{name}"
    text = ["import order67_lean.prices34.Data", "", f"namespace {NS}",
            "set_option maxRecDepth 4096", "set_option maxHeartbeats 2000000", ""]
    parts = []
    for i in range(0, len(codes), CHUNK):
        part = f"{a}Part{i//CHUNK}"
        parts.append(part)
        chunk = codes[i:i+CHUNK]
        text.append(f"private def {part} : Block {a} :=\n"
                    f"  ⟨{len(chunk)}, {hex(pack(chunk))}, by decide +kernel⟩")
    b = f"{a}Blocks"
    j = worst//CHUNK
    text += [f"def {b} : List (Block {a}) := [\n  " + ",\n  ".join(parts) + "]",
             f"theorem {a}Count : ({b}.map Block.size).sum = {a}.count := by decide +kernel",
             f"theorem {a}Attains : Listed {b} {a}.witness := by",
             f"  have h : {j} < {b}.length := by decide +kernel",
             f"  exact ⟨{b}[{j}], List.getElem_mem h, by decide +kernel +revert⟩",
             f"end {NS}\n"]
    return "\n".join(text)


def project(model, sparse, k, group, cap, replay):
    reject_collision(model)  # Check the physical columns too, even for zero prices.
    rows, rhs, labels, s = model
    assert len(set(labels)) == len(labels)
    assert sparse == sorted(sparse) and len(dict(sparse)) == len(sparse)
    assert all(type(i) is int and 0 <= i < len(labels) and type(y) is int and
               y != 0 and (i < s or y < 0) for i, y in sparse)
    e, c, _ = k
    m = c//5
    dim = [dimensions((e, c, t[3], t[-1])) for t in group]
    assert dim == [(replay.bound(t)["W"], replay.bound(t)["WC"]) for t in group]
    U, V = map(max, zip(*dim))
    fixed = dict(A=33, I=0, M=m, Y=34-m, upper=-U, B=-2*cap, rankcost=6,
                 rank=6, strict=25392-1524*(e+c))
    if c == 0 and e in (18, 20):
        fixed["slack"] = -2352 if e == 18 else -6619
    assert fixed == rhs and set(EQ) <= set(labels[:s])
    lower = [z for z in GE if z in fixed]
    assert set(lower) <= set(labels[s:])
    assert (len(rows), len(labels), s) == (
        (18064, 1362, 338) if m else (12648, 1145 if e == 22 else 1146, 242))
    vector = dict(sparse)
    prices = [vector.get(i, 0) for i in range(len(labels))]
    cert = replay.verify(model, prices)
    assert cert == replay.transpose(model, sparse)
    w = dict(zip(labels, prices))
    keep = EQ + [z for z in labels[:s] if w[z] and z not in EQ]
    eqs = len(keep)
    keep += lower + [z for z in labels[s:] if w[z] and z not in lower]
    assert len(keep) == len(set(keep)) < 1024 and BAD.isdisjoint(keep)
    ids = {z: i for i, z in enumerate(keep)}
    values = [w[z] for z in keep]
    assert all(-2**63 <= y < 2**63 for y in values)
    assert all(y <= 0 for y in values[eqs:])
    packed = sum((y+2**63) << (64*i) for i, y in enumerate(values))
    assert values == [(packed >> (64*i)) % 2**64 - 2**63 for i in range(len(values))]
    # B may have a nonzero ordinary multiplier. Its objective entry is additional.
    rates = values + [SCALE]
    codes, costs = [], []
    for tag, col in rows:
        B = col.get("B", 0)
        assert B == (-tag[3] if tag[0] in ("A", "M") else 0)
        terms = [(ids[z], x) for z, x in col.items() if x and z in ids]
        if B:
            terms.append((len(keep), B))
        codes.append(encode(terms))
        costs.append(sum(rates[i]*x for i, x in terms))
        assert costs[-1] == SCALE*B + sum(w.get(z, 0)*x for z, x in col.items())
    lo = min(costs)
    assert lo <= 0
    worst = costs.index(lo)
    const = sum(w[z]*x for z, x in fixed.items())
    assert const-MASS*lo == cert[0]
    raw = []
    for t in group:
        d, x = t[3], t[-1]
        variable = dict(D=d, e=e+c, u=d-e-c, x=x, T=c, S=0)
        assert all(replay.bound(t)[z] == v for z, v in variable.items())
        raw.append(const + sum(w[z]*v for z, v in variable.items()))
        assert (raw[-1]-MASS*lo)//(2*SCALE) == replay.upper(cert, t)
    nxt = (max(raw)-MASS*lo)//(2*SCALE)
    assert nxt < cap
    fields = [e, c, U, V, cap, nxt, len(rows), lo, max(raw), len(keep), eqs]
    positions = {z:i for i, z in enumerate(labels)}
    rowmap = [[positions[z], z, "eq" if i < eqs else "ge", w[z]] for i, z in enumerate(keep)]
    rowmap.append([positions["B"], "B", "objective", SCALE])
    return fields, packed, codes, worst, rowmap


def lean_list(rows):
    return "[\n  " + ",\n  ".join("⟨"+", ".join(map(str, row))+"⟩" for row in rows) + "]"


def generate(out):
    check_sources()
    sys.path.insert(0, str(INTERVAL/"by_high/H34"))
    import CollisionFree as replay
    import Dual
    assert Dual.SCALE == SCALE
    masks = [(*k, v) for k, _, v in json.loads(gzip.decompress(replay.TRIAL.read_bytes()))]
    groups = replay.groups(None)
    cells = partition(masks, groups)
    prices = json.loads(gzip.decompress(replay.PRICES.read_bytes()))
    assert len(prices) == 14
    header = ["import order67_lean.prices34.Columns", "", "/- Generated by Extract.py. -/",
              f"namespace {NS}", ""]
    result = header.copy()
    domain = ["import order67_lean.prices34.Domain", "", "/- Generated by Extract.py. -/",
              f"namespace {NS}", "", "def masks : List Mask := " + lean_list(masks),
              "def points : List Point := " + lean_list(cells), f"end {NS}\n"]
    (out/"Trial.lean").write_bytes("\n".join(domain).encode())
    used = 0
    for k, group in groups:
        cap = 25 if k[1] else 27
        while cap >= 0:
            key0, b, sparse = prices[used]
            used += 1
            name = f"{used:02}"
            assert tuple(key0) == k and b == cap
            model = replay.make_model(group, cap)
            fields, packed, codes, worst, rowmap = project(model, sparse, k, group, cap, replay)
            print(name, *fields, "argmin", worst, "words", max((c.bit_length()+31)//32 for c in codes),
                  flush=True)
            result += [f"-- Attaining column {worst} (zero based).",
                       f"def price{name} : Card :=\n  ⟨"+", ".join(map(str, fields))+
                       f",\n   {hex(packed)},\n   {hex(codes[worst])}⟩\n"]
            (out/f"Price{name}.lean").write_bytes(module(name, codes, worst).encode())
            (out/f"Map{name}.json").write_bytes((json.dumps(rowmap, separators=(",", ":"))+"\n").encode())
            cap = fields[5]
    assert used == len(prices)
    (out/"Data.lean").write_bytes(("\n".join(result)+f"\nend {NS}\n").encode())


if __name__ == "__main__":
    assert len(sys.argv) == 2, "Supply a private output directory"
    dest = Path(sys.argv[1]).resolve()
    assert not dest.is_relative_to(HERE.parents[1])
    dest.mkdir(parents=True, exist_ok=True)
    generate(dest)
