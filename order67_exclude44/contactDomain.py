"""Transfer the profile of each additional ten between the two sides."""
from collections import Counter, defaultdict
import csv
import sys
from matchExtrema36 import step


def passes(r, pools):
    key, D, a, b, f, B, j, k, s, t, e = r
    if key == 'max9':
        return True
    S = 10-j-k, j, k
    R = a-S[0], b-j, f-1-k
    H = pools['heavy10',a,b,f]
    M = pools['min10',a,b,f]
    A = pools['any10',a,b,f]
    if not H or not M:
        return False
    highest = s if key == 'heavy10' else max(u[2] for u in H)
    lowest = e if key == 'min10' else min(u[4] for u in M)

    def fits(v):
        if v[2] > highest or v[4] < lowest:
            return False
        if key == 'heavy10' and v[2] == s:
            return v[4] > e or (v[4] == e and v in H)
        if key == 'min10' and v[4] == e:
            return v[2] < s or (v[2] == s and v in M)
        return True

    for adjacent in (0, 1):
        if not (S if adjacent else R)[2]:
            continue
        options = set()
        for n, m, q, u, d in A:
            if m < adjacent or not fits((n,m,q,u,d)):
                continue
            # Remove the pivot from the second ten's neighbour population.
            counts = 10-n-m, n, m-adjacent
            low = tuple(max(0, counts[i]-R[i]+int(i==2 and not adjacent)) for i in range(3))
            high = tuple(min(counts[i], S[i]-int(i==2 and adjacent)) for i in range(3))
            if any(x>y for x,y in zip(low, high)):
                continue
            for c in range(max(sum(low),2), min(sum(high),5 if adjacent else 7)+1):
                if not adjacent and c <= 3 and min(u,t) >= 19 and high[1]+high[2] == 0:
                    continue
                options.add(c)
            if len(options) == (4 if adjacent else 6):
                break
        if not options:
            return False
        if not adjacent and 6*R[0]+7*R[1]+(10-min(options))*R[2] < 2*e:
            return False
        if adjacent and 4*S[0]+5*S[1]+max(options)*S[2] < 2*t:
            return False
    return True


def solve(rows):
    while True:
        pools = defaultdict(set)
        for key,D,a,b,f,B,j,k,s,t,e in rows:
            pools[key,a,b,f].add((j,k,s,t,e))
        new = [r for r in rows if passes(r,pools)]
        print('contact', Counter((r[0],r[-1]) for r in set(rows)-set(new)), file=sys.stderr)
        while (m := step(new)) != new:
            print('matching', Counter((r[0],r[-1]) for r in set(new)-set(m)), file=sys.stderr)
            new = m
        if new == rows:
            return rows
        rows = new


if __name__ == '__main__':
    with open('domainNineLimit.csv') as source:
        data = csv.reader(source)
        header = next(data)
        rows = [(k,*map(int,r)) for k,*r in data]
    rows = solve(rows)
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(header)
    out.writerows(rows)
