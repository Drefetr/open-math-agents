"""Keep an extremal witness for each ten profile, respecting ties."""
import csv
import sys
from collections import Counter, defaultdict


def step(rows):
    pools = defaultdict(set)
    for name, D, a, b, f, B, j, k, s, t, e in rows:
        if D == 10:
            assert s == j + 2*k and B == b + 2*f and 2*e == 24 + B + 2*t - 2*s
            pools[name,a,b,f].add((j,k,s,t,e))

    def valid(name,D,a,b,f,B,j,k,s,t,e):
        if name == 'max9':
            return True
        r = j,k,s,t,e
        if r not in pools['any10',a,b,f]:
            return False
        H = pools['heavy10',a,b,f]
        M = pools['min10',a,b,f]

        def pair(v):
            # Distinct tens either see each other or both miss another ten.
            return (k >= 1 and v[1] >= 1) or (k <= f-2 and v[1] <= f-2)

        if name == 'heavy10':
            return r in M or any(v[2] < s and v[4] < e and pair(v) for v in M)
        if name == 'min10':
            return r in H or any(v[2] > s and v[4] > e and pair(v) for v in H)
        assert name == 'any10'
        return ((r in H or any((-v[2],v[4]) < (-s,e) and pair(v) for v in H))
                and (r in M or any((v[4],-v[2]) < (e,-s) and pair(v) for v in M)))

    return [r for r in rows if valid(*r)]


if __name__ == '__main__':
    with open(sys.argv[1]) as source:
        data = csv.reader(source)
        header = next(data)
        rows = [(name,*map(int,r)) for name,*r in data]
    assert len(set(rows)) == len(rows)
    while True:
        after = step(rows)
        if rows == after:
            break
        print(Counter((r[0],r[-1]) for r in set(rows)-set(after)),file=sys.stderr)
        rows = after
    for name,other in [('min10','heavy10'),('heavy10','min10')]:
        subset = {r[1:] for r in rows if r[0] == other}
        assert all(r[1:] in subset for r in rows if r[0] == name
                   and ((name == 'min10' and (r[-1] == 36 or r[-2] >= 19)) or (name == 'heavy10' and r[-2] <= 11)))
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(header)
    out.writerows(rows)
