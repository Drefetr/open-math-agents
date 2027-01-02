"""Exact duplicate-contact LP. Only NetworkX is needed outside --check.

Input JSON: {"epsilon":"1/2","seed":{"s1":["v"],"s2":["v"]},
             "ordinary":{"x":2,"y":2},"queries":[{"r":2,"D":4,"B":3}]}
Use distinct left labels. Right labels are local to the right shore.
Admissibility of the frequency law is a separate mathematical hypothesis.
"""
from fractions import Fraction as Q
from math import lcm
import json
import sys

import networkx as nx


class CutPrices:
    def __init__(self, seed, ordinary, epsilon, weights=None):
        self.rows = {i: frozenset(row) for i, row in seed.items()}
        self.ordinary = ordinary = {i: Q(str(d)) for i, d in ordinary.items()}
        right = set().union(*self.rows.values())
        self.weights = {v: Q(str(weights[v])) if weights is not None else Q(1)
                        for v in right}
        self.mass = {i: sum((self.weights[v] for v in row), Q(0))
                     for i, row in self.rows.items()}
        self.eps = Q(str(epsilon))
        if not 0 < self.eps < 1 or self.rows.keys() & self.ordinary.keys():
            raise ValueError("Need 0 < epsilon < 1 and disjoint left labels")
        if any(d < 0 for d in (*ordinary.values(), *self.weights.values())):
            raise ValueError("Contact weights and ordinary costs must be nonnegative")
        self.gamma = self.eps / 4
        self.prices = {i: Q(d) for i, d in ordinary.items()}
        self.allocation = {}
        self.flows = 0
        self.blocks = []
        self._partition()
        self.blocks.extend((Q(d), (i,), False) for i, d in ordinary.items())
        self.blocks.sort(key=lambda z: z[0])
        self.verify_prices()

    def _partition(self):
        # Local problem has already removed the earlier blocks' neighbours.
        # Integer scale avoids tolerances even at simultaneous breakpoints.
        g, scale = self.gamma.numerator, self.gamma.denominator
        unit = lcm(*(w.denominator for w in self.weights.values()))
        weight = {v: int(unit*w) for v, w in self.weights.items()}
        mass = {i: int(unit*w) for i, w in self.mass.items()}
        todo = [self.rows] if self.rows else []
        while todo:
            rows = todo.pop()
            count = len(rows)
            right = set().union(*rows.values())
            total = g*sum(mass[i] for i in rows)+(scale-g)*sum(weight[v] for v in right)
            denominator = scale*count*unit
            price = Q(total, denominator)
            net = nx.DiGraph()
            source, sink = 0, 1
            net.add_nodes_from([source, sink])
            clients = {i: (0, i) for i in rows}
            sellers = {v: (1, v) for v in right}
            # Positive demands go on the source side. Negative demands
            # require a sink arc even if the client has no neighbours.
            demand = {i: total-count*g*mass[i] for i in rows}
            supply = sum(max(0, x) for x in demand.values())
            for i, x in demand.items():
                net.add_edge(source, clients[i], capacity=max(x, 0))
                if x < 0:
                    net.add_edge(clients[i], sink, capacity=-x)
                for v in rows[i]:
                    net.add_edge(clients[i], sellers[v], capacity=supply+1)
            for v in right:
                net.add_edge(sellers[v], sink, capacity=(scale-g)*count*weight[v])
            flow = nx.algorithms.flow.preflow_push(net, source, sink)
            self.flows += 1
            if flow.graph["flow_value"] == supply:
                # Full demand and the all-client cut tie. No negative
                # client is possible, as all right capacities must be filled.
                for i in rows:
                    self.prices[i] = price
                    for v in rows[i]:
                        value = flow[clients[i]][sellers[v]]["flow"]
                        if value:
                            self.allocation[i, v] = Q(value, denominator)
                self.blocks.append((price, tuple(rows), True))
                continue
            reach = {source}
            stack = [source]
            while stack:
                for node, data in flow[stack.pop()].items():
                    if node not in reach and data["flow"] < data["capacity"]:
                        reach.add(node)
                        stack.append(node)
            left = {i: row for i, row in rows.items() if clients[i] in reach}
            assert 0 < len(left) < count
            covered = set().union(*left.values())
            todo.append({i: row-covered for i, row in rows.items() if i not in left})
            todo.append(left)

    def verify_prices(self):
        incoming = {i: self.gamma*w for i, w in self.mass.items()}
        outgoing = dict.fromkeys(set().union(*self.rows.values()), Q(0))
        for (i, v), amount in self.allocation.items():
            assert v in self.rows[i] and amount >= 0
            incoming[i] += amount
            outgoing[v] += amount
        assert all(z == (1-self.gamma)*self.weights[v] for v, z in outgoing.items())
        assert all(incoming[i] == self.prices[i] for i in incoming)
        minimum = {}
        for i, row in self.rows.items():
            for v in row:
                minimum[v] = min(self.prices[i], minimum.get(v, self.prices[i]))
        assert all(self.prices[i] == minimum[v] for i, v in self.allocation)

    def solve(self, r, D, B=None):
        if not (isinstance(r, int) and isinstance(D, int)
                and 1 <= r <= D <= len(self.prices) and len(self.rows) <= r):
            raise ValueError("Need |S| <= r and 1 <= r <= D <= |U|")
        caps = {i: 1-self.eps if i in self.rows else Q(r, D) for i in self.prices}
        p = dict.fromkeys(self.prices, Q(0))
        remaining = Q(r)
        for price, group, _ in self.blocks:
            x = min(caps[group[0]], remaining/len(group))
            for i in group:
                p[i] = x
            remaining -= len(group)*x
            if not remaining:
                break
        if remaining:
            raise ValueError("Frequency box infeasible")
        t = {}
        for i, row in self.rows.items():
            for v in row:
                t[v] = max(t.get(v, Q(0)), p[i])
        ordinary = sum((p[i]*d for i, d in self.ordinary.items()), Q(0))
        raw = sum((p[i]*w for i, w in self.mass.items()), Q(0))
        cost = ordinary+self.gamma*raw+(1-self.gamma)*sum(self.weights[v]*x for v, x in t.items())
        dual = price*r-sum(caps[i]*max(price-v, 0) for i, v in self.prices.items())
        assert sum(p.values()) == r and dual == cost
        result = dict(p=p, t=t, optimum=cost, dual=dual, threshold=price,
                      duplicate_credit=ordinary+raw-cost)
        if B is not None:
            result.update(margin=Q(str(B))-cost, strict=cost < Q(str(B)))
        return result


def checks():
    # Independent LP computation using one epigraph variable per right point.
    from random import Random
    from scipy.optimize import linprog
    rng = Random(151)
    tests = 0
    for trial in range(120):
        n, m = rng.randint(1, 8), rng.randint(1, 8)
        rows = {i: [v for v in range(m) if rng.random() < 0.4] for i in range(n)}
        other = {i: rng.randrange(9) for i in range(n, 3*n+3)}
        weights = dict.fromkeys(range(m), 1)
        if trial >= 60:
            weights = {v: Q(rng.randrange(12), rng.randrange(1, 9)) for v in weights}
            other = {i: Q(d, rng.randrange(1, 7)) for i, d in other.items()}
        cp = CutPrices(rows, other, Q(rng.randrange(1, 10), 10),
                       None if trial < 60 else weights)
        assert cp.flows <= 2*n-1
        size = len(cp.prices)
        obj = [float(cp.gamma*sum(weights[v] for v in row)) for row in rows.values()]
        obj += list(map(float, other.values()))+[float((1-cp.gamma)*w) for w in weights.values()]
        req = []
        for i, row in rows.items():
            for v in row:
                a = [0]*(size+m)
                a[i], a[size+v] = 1, -1
                req.append(a)
        for r, D in [(n, 2*n), (n+1, 2*n+1), (2*n, 2*n+3)]:
            caps = [(0, float(1-cp.eps))]*n+[(0, r/D)]*len(other)+[(0, None)]*m
            result = linprog(obj, A_ub=req or None, b_ub=[0]*len(req) or None,
                             A_eq=[[1]*size+[0]*m], b_eq=[r], bounds=caps)
            assert result.success
            answer = cp.solve(r, D)
            assert abs(result.fun-float(answer["optimum"])) < 1e-7
            tests += 1
    # Repeated shared edge, expensive seed and slack zero-contact case.
    cp = CutPrices({"a": [1, 2], "b": [1, 2], "c": list(range(10))},
                   {str(x): 3 for x in range(7)}, "1/2")
    assert cp.prices["a"] == cp.prices["b"] == Q(9, 8)
    assert cp.prices["c"] == Q(33, 4)
    cp.solve(3, 6)
    assert CutPrices({}, {"0": 0}, "1/2").solve(1, 1, 0)["strict"] is False
    try:
        CutPrices({"a": []}, {}, "1/2").solve(1, 1)
    except ValueError:
        pass
    else:
        raise AssertionError("infeasible box accepted")
    for r in (5, 15, 50):
        D = r*r
        cp = CutPrices({i: list(range(8)) for i in range(r)},
                       {i: 8 for i in range(r, D)}, "1/2")
        ans = cp.solve(r, D, 6*r)
        assert ans["optimum"] == Q(9*r+7, 2) and ans["strict"]
        assert 8*r-7*(r-1)*Q(r, D) >= 6*r
    print("Exact primal/dual and independent LP checks passed:", tests)


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        checks()
    else:
        data = json.load(sys.stdin)
        cp = CutPrices(data["seed"], data["ordinary"], data["epsilon"], data.get("weights"))
        print(json.dumps(dict(prices=cp.prices, flows=cp.flows,
                              allocation=[[i, v, z] for (i, v), z in cp.allocation.items()],
                              answers=[cp.solve(**q) for q in data["queries"]]),
                         default=str, indent=2))
