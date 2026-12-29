"""Produce small witnesses for the switch lemma in Two.md. Python 3."""
from itertools import combinations
import json

N = 13
V = range(N)
X = {6, 8, 10, 12}
Y = {7, 9, 11}

def edges(s):
    return sum((b-a) % N in (1, 5, 8, 12) for a, b in combinations(s, 2))

def mask(s):
    return sum(1 << i for i in s)

def main():
    tops = [set(t) for t in combinations(V, 4) if not edges(t)]
    rows = []
    for k in range(N+1):
        for f in combinations(V, k):
            if edges(f) > 1:
                continue
            r = set(f)
            def witness(exclude):
                return next((mask(t) for t in tops if not t & (r | exclude)), 0)
            rows.append([mask(r), witness(Y), witness(X), witness(Y | {0, 5})])
    print('{"tops": ' + json.dumps(list(map(mask, tops))) + ', "rows": [')
    print(',\n'.join(map(json.dumps, sorted(rows))))
    print("]}")

if __name__ == "__main__":
    main()
