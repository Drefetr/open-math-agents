"""Integral high-excess deletion counts in the order-177 crossing table.

Reconstruct the certificates and replay the full interval at the smallest
Z permitted by each flag. All arithmetic uses Python integers.
"""
import csv
import io
from pathlib import Path
import re

from live177 import archived
from search_bare177 import crossing
from search_eight177 import FLAGS, ROOTS, SOURCE, light, mass, support, validate
from search_fringe177 import render
from search_maximum177 import records
from search_spectrum177 import endpoints, scaled

TABLE = Path(__file__).with_name("z177.csv")
BLOCKS = [f"ZBlock{i:02d}_177" for i in range(1, 32)]


def block_text(block):
    text = """import ZProfile177

namespace Erdos151.Cap21.Limit.High
open LiveCell Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
    for k, pair in block:
        for side, (code, (i, j), h, size, x, den, rows) in zip(("Top", "Zero"), pair, strict=True):
            key = f"Z{side}{k}_177"
            prefix = render(k, (code, h, [(i, j)], den, rows)).split("def block")[0]
            text += prefix.replace(f"H{k:02d}_177", key)
            flags = ",".join("true" if bit == "1" else "false" for bit in code)
            text += f"""theorem z{side}{k} : Fixed ⟨{i},{j}⟩ ⟨{flags}⟩ {h} {size-h} {x} 1 := by
  apply one (p:=⟨⟨{flags}⟩,⟨{i},{j}⟩,{x}⟩) (h:={h}) (a:={size-h})
    (D:={den}) (L:={key}Hosts) (U:={key}Entries)
  · decide +kernel
  · decide +kernel

#print axioms z{side}{k}

"""
    return text+"end Erdos151.Cap21.Limit.High\n"


def positive_endpoints():
    """Read the new integer-Z profiles, indexed by the old maximum points."""
    high = [(k, rec) for k, rec in enumerate(records(), 1) if rec[0][1] == "1"]
    assert len(high) == 61
    for index, module in enumerate(BLOCKS):
        text = (SOURCE/f"{module}.lean").read_text()
        block = []
        for k, (code, p, top, h, a, _, _) in high[2*index:2*index+2]:
            pair = []
            for side, x in (("Top", top), ("Zero", 0)):
                key = f"Z{side}{k}_177"
                rows = archived(module, key)
                den = int(re.search(rf"\(D:=(\d+)\) \(L:={key}Hosts\)", text).group(1))
                assert den > 0 and support(rows)[1] == den
                pair.append((code, p, h, h+a, x, den, rows))
            block.append((k, pair))
            yield (code, p), (top, h, a, (*pair[1][-2:], f"zZero{k}"),
                              (*pair[0][-2:], f"zTop{k}"))
        assert text == block_text(block), module


def assignments():
    old = endpoints()
    new = dict(positive_endpoints())
    assert set(new) == {key for key in old if key[0][1] == "1"}
    for key, record in sorted(old.items()):
        z = int(key[0][1])
        for den, rows, _ in record[3:]:
            raw = support(rows)[1]
            if z:
                # Both previous endpoints (hence every mixture) were fractional.
                assert den < raw < 2*den
            else:
                assert raw == 0
        chosen = new.get(key, record)
        assert chosen[:3] == record[:3]
        yield key, chosen


def replay():
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers",
                     "X", "min_Z", "witness_H", "witness_A", "common_denominator",
                     "zero_proof", "maximum_proof"])
    totals = dict.fromkeys(FLAGS, 0)
    pairs = set()
    for (code, p), (top, h, a, zero, high) in assignments():
        z = int(code[1])
        d, left, low_proof = zero
        e, right, high_proof = high
        den = d*e*top if top else d
        assert den > 0
        for x in range(top+1):
            rows = scaled(left, e*(top-x)) + scaled(right, d*x) if top else left
            assert all(n > 0 for n, *_ in rows)
            assert crossing(rows) == x*den
            assert mass(rows)[ROOTS[code[1]]] >= den
            assert light(rows) == a*den and support(rows)[:2] == (h*den, z*den)
            gone = [(n, data[4]) for n, role, data, _ in rows if role in ("pre", "last")]
            assert sum(n for n, _ in gone) == 36*den
            assert sum(n for n, excess in gone if excess >= 12) == z*den
            assert all(role == "pre" and tuple(data[:6]) == (21, 0, 0, 21, 13, 0)
                       for _, role, data, _ in rows if role in ("pre", "last") and data[4] >= 12)
            validate(rows, den, p, code, True)
            writer.writerow([*code, *p, x, z, h, a, den, low_proof, high_proof])
            totals[code] += 1
            pairs.add((code, p, x))
    assert list(totals.values()) == [238, 249, 862, 922] and len(pairs) == 2271
    return out.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert replay() == TABLE.read_text()
    print("177 exact Z, all 2,271 branch/X pairs retained, minimum Z = 0 for 1,100 "
          "and 1 for 1,171. Checked 122 replacement endpoints.")
