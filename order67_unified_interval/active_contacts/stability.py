"""Integer replay of the second active-contact table. No optimiser is used."""
from collections import defaultdict
import csv
import io
import json

from contacts import BASE, states
from deletion_rows import delete_count
from stability_rows import cases, extended
from verify import SCALE, deletion_table


class Ledger:
    """All columns are regenerated, including deletion states."""
    def __init__(self, data, a):
        self.a = a
        self.highs = range(33, 68-a)
        self.eq, self.rhs, columns = extended(a, states(data, a))
        self.rows = defaultdict(list)
        self.state = defaultdict(dict)
        self.start = []
        self.tags = []
        groups = defaultdict(list)
        for i, (tag, row, obj) in enumerate(columns):
            self.tags.append(tag)
            self.start.append(-SCALE*obj.get('X', 0))
            family = tag[0] if tag[0] in ('v','g','s') else 'aux'
            groups[family].append(i)
            if family == 's':
                _, E, D, loss = tag
                assert D not in self.state[E]
                self.state[E][D] = i
            for k, v in row.items():
                assert type(v) is int
                if v:
                    self.rows[k].append((i, v))
        self.caps = []
        for key, cap in [('v', 67), ('g', 67), ('aux', 50000)]:
            ids = groups[key]
            assert ids == list(range(ids[0], ids[-1]+1))
            self.caps.append((slice(ids[0], ids[-1]+1), cap))
        assert set(groups) == {'v','g','s','aux'}

    def price(self, E, y):
        """Return the allowance and the exact residual at every column."""
        need = delete_count(self.a, E)
        residual = self.start.copy()
        for k, p in y.items():
            assert type(p) is int and (p >= 0 or k in self.eq) and k in self.rows, k
            if k.startswith(('all', 'out')):
                assert int(k[3:]) >= need
            for i, v in self.rows[k]:
                residual[i] += v*p
        allowances = [max(0, max(residual[part]))*cap for part,cap in self.caps]
        return sum(self.rhs.get(k,0)*p for k,p in y.items()), allowances, residual

    def evaluate(self, E, y):
        base, allowance, residual = self.price(E, y)
        constant = base - sum(allowance)
        values = {D:constant-residual[i] for D,i in self.state[E].items()}
        return values, y.get('high',0), y.get('boundary',0), y.get('few',0)


def score(line, H, D, c, mixed_cap):
    values, h, b, f = line
    return values[D] + h*H + b*c - f*(H if mixed_cap is None else mixed_cap)


def bound(lines, a, H, D, crossing=None):
    """None if c is incompatible with every boundary case."""
    result = []
    for b, lim in cases(67-a-H):
        if crossing is not None and crossing < b:
            continue
        c = b if crossing is None else crossing
        result.append(max(score(v,H,D,c,lim) for v in lines))
    return min(result) if result else None


def ceil(t):
    return -((-t)//SCALE)


def replay(data, prices, write=False):
    assert set(prices) == set(map(str, range(24,35)))
    rows = []
    count = 0
    for a in range(24,35):
        C = Ledger(data, a)
        block = prices[str(a)]
        assert set(block) == set(map(str, C.state))
        for E, items in C.state.items():
            lines = [C.evaluate(E, y) for y in block[str(E)]]
            assert lines
            count += len(lines)
            for H in C.highs:
                lo = min(ceil(bound(lines,a,H,D)) for D in items)
                rows.append([H,a,E,delete_count(a,E),min(lo,4*H+1)])
        print('Verified', a, 'using', len(C.tags), 'columns', flush=True)
    rows.sort()
    table = io.StringIO()
    w = csv.writer(table, lineterminator='\n')
    w.writerow(['H','a','E','hitting_size','X_min'])
    w.writerows(rows)
    if write:
        (BASE/'stability.csv').write_text(table.getvalue())
    else:
        assert table.getvalue() == (BASE/'stability.csv').read_text()
    print(count, 'integer prices for', len(rows), 'groups')
    for h in range(33,44):
        low = min(x for H,a,E,j,x in rows if h == H)
        print(h, low, [(a,E) for H,a,E,j,x in rows if h == H and x == low])
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    replay(deletion_table(), json.loads((BASE/'Stability.json').read_text()))
