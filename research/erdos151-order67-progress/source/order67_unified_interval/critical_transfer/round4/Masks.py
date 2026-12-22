"""Transfer only proved union exclusions to the 110-edge Hall fibre."""
import csv
from pathlib import Path
from collections import Counter
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

root = Path(__file__).resolve().parent
fields = "E e D aa u m5 m6 m7".split()


def replay(union, output):
    with open(union) as f:
        supported = {int(r["E"]) for r in csv.DictReader(f) if int(r["keep"])}
    assert supported == {18, 20}
    counts = Counter()
    seen = set()
    with (root.parents[1]/"hall/edge110/Survivors.csv").open() as f, open(output,"w",newline="") as g:
        writer = csv.writer(g, lineterminator="\n")
        writer.writerow(fields+["Xmask","retained_Xmask","reason"])
        for row in csv.DictReader(f):
            key = tuple(int(row[x]) for x in fields)
            assert key not in seen
            seen.add(key)
            E,e,D,B,u,*_ = key
            orig = int(row["Xmask"])
            assert orig>0 and e==20 and E in (16,18,20)
            assert D>=e+u and 125-e-2*B-u>=D-e-u
            keep = orig if E in supported else 0
            assert keep & ~orig == 0
            writer.writerow([*key,orig,keep,"untested" if keep else "Union.csv M_R=108"])
            counts[E,"input"] += orig.bit_count()
            counts[E,"output"] += keep.bit_count()
    assert len(seen)==588 and len({key[2:] for key in seen})==196
    for E in (16,18,20):
        keys = [k for k in seen if k[0]==E]
        assert len(keys)==196 and len({k[2] for k in keys})==26
        print(E, len(keys), counts[E,"input"], counts[E,"output"])
    for label in ("input","output"):
        print(label, sum(counts[E,label] for E in (16,18,20)))


if __name__=="__main__":
    replay(*sys.argv[1:])
