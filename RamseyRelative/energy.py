"""Exact checks for Energy.md. Run python3 -B RamseyRelative/energy.py."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def even(x):
    return x + x % 2


def modes(m, q, beta):
    """Pairs of extra live loss and energy above eight, in fixed order."""
    a = even(m)
    return ((0, 2*m), (11, max(a, 2*m-8)), (12, a), (q-1, max(even(beta), a)-8))


def refined_modes(m, q, beta):
    """Add the crossing paid twice when all lost vertices have internal witnesses."""
    yield (0, 2*m)
    for t in range(12, max(q,13,9+m)+1):
        u = max(0,9+m-t)
        drop = 8+m if t < q else min(8+m,beta+2*u)
        yield t-1, even(max(drop, m+u, 2*m if t == 12 else 0))-8


def advance(row, choices):
    return [min(row[g-w]+v for w, v in choices if w <= g)
            for g in range(len(row))]


def dp(ms, gap, q, beta, menu=modes):
    """All prefix costs for all upper budgets 0..gap."""
    rows = [[0]*(gap+1)]
    for m in ms:
        rows.append(advance(rows[-1], tuple(menu(m, q, beta))))
    return rows


def simultaneous(ms, gap, q, beta, upper):
    """Minimum feasible cumulative cost under stage-dependent ceilings.
    State b is *actual* live slack. An uncharged additional loss is allowed.
    A None return value means infeasibility. upper(i,b) is integer-valued.
    """
    inf = 1 + sum(max(v for _,v in modes(m,q,beta)) for m in ms)
    row = [0 if upper(len(ms),b) >= 0 else inf for b in range(gap+1)]
    for i in reversed(range(len(ms))):
        for b in range(1,gap+1):
            row[b] = min(row[b],row[b-1])  # allow a smaller next slack
        best = advance(row,modes(ms[i],q,beta))
        row = [x if x <= upper(i,b) else inf for b,x in enumerate(best)]
    return row[-1] if row[-1] < inf else None


def ordered(ms, gap, q, beta):
    """Independent count test by monotone exchange."""
    prefix = [[0]*4]
    for m in sorted(ms, reverse=True):
        prefix.append([t+v for t, (_, v) in zip(prefix[-1], modes(m, q, beta))])
    best = prefix[-1][0]
    for t in range(1 + min(len(ms), gap//(q-1))):
        rem = gap - (q-1)*t
        for b in range(1 + min(len(ms)-t, rem//12)):
            h = min(len(ms), t+b+(rem-12*b)//11)
            best = min(best, prefix[t][3] + prefix[t+b][2]-prefix[t][2]
                       + prefix[h][1]-prefix[t+b][1] + prefix[-1][0]-prefix[h][0])
    return best


def scalar(ms, gap, q, beta):
    """Best original potential over all nonnegative real slopes."""
    lines = [((0, 2*m), (11, m), (q-1, min(m, beta-8))) for m in ms]
    slopes = {F(0)}
    for triples in lines:
        for a, b in triples:
            for c, d in triples:
                if c > a and b > d:
                    slopes.add(F(b-d, c-a))
    return max((sum(min(b+a*x for a, b in terms) for terms in lines) - gap*x, x)
               for x in slopes)


def comparisons(ms, gap, q=20, beta=16):
    assert min(ms, default=0) >= 0 and gap >= 0 and q >= 12 and beta >= 16
    a = sorted(ms, reverse=True)
    variable = 2*sum(ms) - sum(a[:gap//11]) - sum(max(0, m+8-beta) for m in a[:gap//(q-1)])
    reach = sum(min(m, 8) for m in a) + sum(a[gap//11:])
    value, slope = scalar(ms, gap, q, beta)
    exact = dp(ms, gap, q, beta)[-1][-1]
    assert exact == ordered(ms, gap, q, beta)
    refined = dp(ms, gap, q, beta, menu=refined_modes)[-1][-1]
    assert refined >= exact >= max(variable, value, reach)
    return variable, reach, value, slope, exact, refined


def forecast(C, rows, k, q=20, beta=16, *, coupled=True):
    """Touch iteration on root rows. 'coupled=False' reproduces Variable.md."""
    c, s = C-8, len(rows)
    g = s-q-k
    E = sum(e for e, _, _ in rows)
    sigma = E-beta-8*k
    assert k > 0 and g >= 0 and all(0 <= a <= b <= c-e and e >= 0 for e,b,a in rows)
    H = max(3*e+2*b-2*c for e,b,a in rows)
    tests = {}
    for r in range(-2*c, H+1):
        high = [(e,b,a,min(e,(3*e+2*b-2*c-r+3)//3))
                for e,b,a in rows if 3*e+2*b-2*c >= r]
        demand = sum(d for e,b,a,d in high)
        supply = sorted((max(0,8+a+d-e) for e,b,a,d in high), reverse=True)
        capacity = sorted((min(e,(r-1+2*(c-b+a))//3)
                           for e,b,a in rows), reverse=True)
        floor = max(0, (r+2*(c-max(b for e,b,a,d in high))+2)//3)
        tests[r] = floor, supply, demand, capacity
    scores = [H] + [-2*c]*(k-1)
    ms = [0]*k
    while True:
        if coupled:
            pre = dp(ms, g, q, beta, menu=refined_modes)
            post = dp(ms[::-1], g, q, beta, menu=refined_modes)[::-1]
        else:
            prior = [comparisons(ms[i:], g, q, beta)[0] for i in range(k)]
        for i in range(1, k):
            for r in range(scores[i-1], scores[i], -1):
                _, supply, demand, capacity = tests[r]
                U = sigma - demand + sum(supply[:i])
                if not coupled:
                    feasible = prior[i] <= U
                else:
                    feasible = any(capacity[q+k-i+b-1] >= 0 and post[i][b] <= min(
                        sigma-pre[i][g-b], U, sum(capacity[:q+k-i+b])-beta-8*(k-i))
                        for b in range(g+1))
                if not feasible:
                    scores[i] = r
                    break
        new = [tests[r][0] for r in scores]
        assert all(x <= y for x,y in zip(ms,new))
        cost = comparisons(new, g, q, beta)[-1 if coupled else 0]
        if ms == new or cost > sigma:
            return sigma, sum(scores), new, cost
        ms = new


def profiles():
    for s in (70,62):
        src = ROOT / f'Cap19Research/AdaptiveClosure/integer{s}.json'
        data = json.loads(src.read_text())
        rows = [(y[4]-8,y[2],y[3]) for y,n in data["weights"] if len(y)==5 and y[0]
                for _ in range(int(n))]
        assert data['s'] == len(rows) == s
        yield 19, rows, data['k'], []
    for C, name, key, s, k in [(20,'Profiles20','profile160',70,26),
                               (21,'EdgeUnit178','EdgeUnit178Hosts',94,35)]:
        src = ROOT / f'Cap{C}Research/lean/{name}.lean'
        block = src.read_text().split('def '+key+' : Profile := [',1)[1].split(']',1)[0]
        pattern = r'\((\d+),⟨(stay|pre|last),⟨\d+,(\d+),(\d+),(\d+),true⟩,(\d+),(\d+),\d+⟩\)'
        rows, labelled = [], []
        for n, role, b, a, w, e, B in re.findall(pattern,block):
            rows.extend([(int(w)-8,int(b),int(a))]*int(n))
            if role == 'pre':
                labelled.extend([int(e)]*int(n))
        assert (len(rows),len(labelled)) == (s,k)
        yield C, rows, k, labelled


def self_test():
    assert comparisons([11,11],22) == (19,16,22,1,28,28)
    assert comparisons([8],10) == (16,16,F(96,11),F(8,11),16,16)
    assert comparisons([13],19)[-2:] == (8,12)
    # Separate cuts can use different minimisers. The shared assignment cannot.
    assert ordered([12,10],23,20,16) == 24 and ordered([10],23,20,16) == 8
    assert simultaneous([12,10],23,20,16,lambda i,b:[24,10,0][i]) is None
    assert simultaneous([12,10],23,20,16,lambda i,b:[26,10,0][i]) == 26
    count = 0
    for q,beta in [(12,16),(13,17),(20,16),(24,22)]:
        for ms in combinations_with_replacement([0,3,8,9,13,18,25], 3):
            assignments = list(product(*(modes(m,q,beta) for m in ms)))
            for g in (0,10,11,12,q-1,22,24,31,40):
                cost = comparisons(ms,g,q,beta)[-2]
                assert cost == min(sum(v for _,v in trial) for trial in assignments
                                   if sum(w for w,_ in trial) <= g)
                count += 1
    print('Exhaustive three-step checks:', count)


def main():
    self_test()
    print('C s k sigma schedule sumR Variable Reach scalar lambda DP refined discount paid')
    for C,rows,k,labels in profiles():
        s = len(rows)
        for coupled in (False,True):
            sigma, total, ms, cost = forecast(C,rows,k,coupled=coupled)
            if C == 19 and not coupled:
                ref = forecast(C,rows,k,q=21,coupled=False)
                assert (ref[0],ref[1],ref[3]) == {70:(70,-159,20),62:(80,-111,9)}[s]
            line = comparisons(ms,s-20-k)
            assert cost == line[-1 if coupled else 0]
            roots = sorted((e for e,b,a in rows),reverse=True)[:k]
            discount = 2*sum(roots) - ordered(roots,s-20-k,20,16)
            paid = (4*C-16)*k+2*total-2*(sigma+discount)+16+4*min(b-a for e,b,a in rows)
            print(C,s,k,sigma,'coupled' if coupled else 'touch',total,*line,discount,paid)
            if coupled and C == 19:
                data = json.loads((ROOT / f'Cap19Research/AdaptiveClosure/integer{s}.json').read_text())
                room = sum((x[1]+2*x[2] if len(x)==5 else -x[1])*int(n)
                           for x,n in data['weights'])
                assert (paid,room) == {70:(1086,942),62:(772,768)}[s]
        if labels:
            print(C,s,k,sigma,'labelled','-',*comparisons(labels,s-20-k))


if __name__ == "__main__":
    main()
