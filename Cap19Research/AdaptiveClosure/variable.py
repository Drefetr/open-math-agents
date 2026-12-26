"""Exact time-varying threshold tests for a proposed adaptive walk.

See Variable.md.  The output is a necessary condition on a profile.
A pass supplies no graph.  No external optimiser is used.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json

from erosion import score
from profile_check import read


def _top(capacities, steps):
    """Sum the greatest j nonnegative entries of a weighted multiset, for j < steps."""
    result = [0]
    index = 0
    amount = Fraction(0)
    for value, mass in sorted(capacities, reverse=True):
        if value <= 0 or index >= steps - 1:
            break
        while mass and index < steps - 1:
            size = min(mass, 1 - amount)
            result[index] += size * value
            amount += size
            mass -= size
            if amount == 1:
                result.append(result[index])
                amount = Fraction(0)
                index += 1
    # result[i] above is the sum through slot i. The requested indices start
    # with the empty sum, then one slot, two slots, and so on.
    return ([0] + result + [result[-1]] * steps)[:steps]


def _discount(values, count):
    """Price the top entries using the smallest nonnegative optimal offset."""
    ordered = sorted(values, reverse=True)
    count = min(count, len(ordered))
    price = ordered[count] if count < len(ordered) else 0
    cost = count*price + sum(max(0,d-price) for d in ordered)
    assert price >= 0 and cost == sum(ordered[:count])
    return cost


def _cost(minima, L, T, beta, parity):
    """Minimum expenditure allowing arbitrary placements of up to L,T discounts."""
    large = [m + (m % 2 if parity else 0) for m in minima]
    whole = beta - 8 + (beta % 2 if parity else 0)
    first = _discount((2*m-a for m,a in zip(minima, large)), L)
    second = _discount((max(0,a-whole) for a in large), T)
    return 2*sum(minima) - first - second


def variable(prof, *, signed=True, parity=True, iterate=True, use_D=True,
             inactive_budget=False):
    """Check simultaneous thresholds, optionally using a given full deletion histogram D."""
    (C,n,q,beta,_),s,k,weights = read(prof)
    act = Counter()
    for i,m in weights:
        if len(i)==5 and i[0]:
            assert m>0 and 8<=i[4]<=i[1] and i[1]+i[2]<=C and 0<=i[3]<=i[2]
            act[i] += m
    assert 2<=q<=s-k and k>=0 and beta>=8 and sum(act.values())==s<=n
    chosen = act
    if use_D and "D" in prof:
        chosen = Counter()
        for row, count in prof["D"]:
            assert Fraction(count)>0
            chosen[tuple(row)] += Fraction(count)
        assert not (chosen-act) and sum(chosen.values())==k+1
    sigma = sum(m*(i[4]-8) for i,m in act.items())-8*k-beta
    L,T = (s-q-k)//11, (s-q-k)//(q-1)
    max_score = max(score(C,i) for i in act)
    if inactive_budget:
        # Each deleted vertex removes v units of incident load on inactive rows.
        untagged = [(i,m) for i,m in weights if len(i)==2 and not i[0]]
        inactive = [(i,m) for i,m in weights if len(i)==5 and not i[0]]
        assert sum(m for i,m in inactive)==n-s and sum(m for i,m in untagged)==2*(n-s)
        budget = sum((i[1]+2*i[2])*m for i,m in inactive) - sum(i[1]*m for i,m in untagged)
        v = {i:2*(i[2]-i[3])+i[1]-i[4] for i in chosen}
        # 2C bounds v, so the complementary top sum gives an exact bottom sum.
        top = _top([(2*C-v[i],m) for i,m in chosen.items()],k+2)
        remaining = [max(0,budget-2*C*j+top[j]) for j in range(k+1,1,-1)]
    tests = {}
    for r in range(-2*(C-8) if signed else 1,max_score+1):
        d = {i:min(i[4]-8, (score(C,i)-r+3)//3) for i in act if score(C,i)>=r}
        demand = sum(act[i]*d[i] for i in d)
        capacities = [(8+i[3]+d[i]-(i[4]-8),chosen[i]) for i in d if chosen[i]]
        supply = _top(capacities,k)
        if inactive_budget:
            for price in range(1,11):
                charged = [(4*(8+i[3]+d[i]-(i[4]-8))-price*v[i],chosen[i])
                           for i in d if chosen[i]]
                high = _top(charged,k)
                supply = [min(a,(b+price*t)*Fraction(1,4))
                          for a,b,t in zip(supply,high,remaining)]
        tests[r] = [demand-b for b in supply]
    thresholds = [-2*(C-8)]*k
    if k:
        thresholds[0] = max_score
    if chosen is not act and "mdd" in prof:
        room = sum(m*(i[4]-8) for i,m in chosen.items())-Fraction(prof["mdd"])
    else:
        room = None
    levels = [0]*k
    rounds = 0
    while True:
        rounds += 1
        assert all(a>=b for a,b in zip(levels,levels[1:]))
        for r, bounds in tests.items():
            for j,bound in enumerate(bounds):
                if bound > sigma-levels[j]:
                    thresholds[j] = max(r, thresholds[j])
        assert all(a>=b for a,b in zip(thresholds,thresholds[1:]))
        minima = []
        impossible = False
        for r in thresholds:
            options = [i[2] for i in chosen if score(C,i)>=r]
            if not options:
                impossible = True
                break
            minima.append(max(0, (r+2*(C-8-max(options))+2)//3))
        cost = _cost(minima,L,T,beta,parity)
        rejected = impossible or cost>sigma or (room is not None and sum(minima)>room)
        if rejected or not iterate:
            break
        next_levels = [_cost(minima[j:],L,T,beta,parity) for j in range(k)]
        if next_levels==levels:
            break
        assert all(b>=a for a,b in zip(levels,next_levels))
        levels = next_levels
    return dict(sigma=sigma, cost=cost, minima=minima, thresholds=thresholds,
                rounds=rounds, rejected=rejected, missing_choice=impossible,
                forced_sum=sum(minima), room=room)


def _assign(cost):
    """Rectangular integer assignment. Check a minimum by a matching dual."""
    n = len(cost)
    if not n:
        return 0
    m = len(cost[0])
    assert m>=n and all(len(row)==m for row in cost)
    # Augment along edges of zero reduced cost. Slot zero holds the new row.
    u, v, matching = [0]*(n+1), [0]*(m+1), [0]*(m+1)
    for new in range(1,n+1):
        matching[0] = new
        last = 0
        used = set()
        dist = [None]*(m+1)
        pred = [0]*(m+1)
        while matching[last]:
            used.add(last)
            i = matching[last]
            for j in range(1,m+1):
                if j not in used:
                    d = cost[i-1][j-1] - u[i] - v[j]
                    if dist[j] is None or d < dist[j]:
                        dist[j] = d
                        pred[j] = last
            delta, closest = min((dist[j],j) for j in range(1,m+1) if j not in used)
            for j in range(m+1):
                if j in used:
                    u[matching[j]] += delta
                    v[j] -= delta
                else:
                    dist[j] -= delta
            last = closest
        while last:
            matching[last] = matching[pred[last]]
            last = pred[last]
    used = [(i-1,j-1) for j,i in enumerate(matching) if j and i]
    value = sum(cost[i][j] for i,j in used)
    assert sorted(i for i,j in used)==list(range(n))
    assert all(b<=0 for b in v[1:])
    assert all(u[i+1]+v[j+1]<=x for i,row in enumerate(cost) for j,x in enumerate(row))
    assert value==sum(u[1:])+sum(v[1:])
    return value


def distinct(prof, **options):
    """Additional tests when each selected row can only be charged once.

    Distinctness holds for any trace. A deletion histogram, if supplied, lets
    the tests restrict eligible types to its support and check marked room.
    """
    base = variable(prof, **options)
    (C,_,q,beta,_),s,k,weights = read(prof)
    pool = [(i,m) for i,m in weights if len(i)==5 and i[0]]
    if options.get('use_D', True) and "D" in prof:
        pool = [(tuple(i),Fraction(m)) for i,m in prof["D"]]
    rs = base["thresholds"]
    bs = _top([(i[2],m) for i,m in pool],k+1)
    lower = max(-(-(sum(rs[:j])+2*(C-8)*j-2*bs[j])//3) for j in range(k+1))
    missing = base["missing_choice"]
    assignment = None
    if all(m.denominator==1 for i,m in pool):
        slots = [i for i,m in pool for _ in range(int(m))]
        forbidden = C*k+1
        entries = [[max(0,(r+2*(C-8-i[2])+2)//3) if score(C,i)>=r else forbidden
                    for i in slots] for r in rs]
        optimum = _assign(entries)
        if optimum >= forbidden:
            missing = True
        else:
            assignment = optimum
            assert assignment >= lower
    forced = max(base["forced_sum"],lower,assignment or 0)
    # Any j steps with excess >= minima[j] also have at most C-8 excess.
    # For a bound on the total, allow each exceptional step the largest saving.
    L = min(k,(s-q-k)//11)
    T = min(k,(s-q-k)//(q-1))
    total = max(base["cost"],2*forced - L*(C-8) - T*max(0,C-beta))
    room = base["room"]
    return dict(prefix=lower, assignment=assignment, total=total,
                rejected=missing or total>base['sigma'] or (room is not None and forced>room))


def schedule_payment(prof, *, max_excess=False, exterior=False, peak=False, **options):
    """Compare the additional walk payment floor to the whole-terminal upper bound.

    max_excess caps the two discounts by the largest root excess in the pool.
    peak uses LastFloor.of_few with all root active rows.
    exterior retains each candidate final vertex's bare edges outside S.
    """
    base = variable(prof, **options)
    (C,n,q,beta,_),s,k,weights = read(prof)
    hosts = [(i,m) for i,m in weights if len(i)==5]
    terms = [(i,m) for i,m in weights if len(i)==2]
    assert sum(m for i,m in hosts)==n and sum(m for i,m in terms)==2*(n-k-1)
    pool = [i for i,m in hosts if i[0]]
    if options.get('use_D', True) and "D" in prof:
        pool = [tuple(i) for i,m in prof["D"]]
    h = max(i[4]-8 for i in pool) if max_excess else C-8
    last = 16 + (4*min(i[2]-i[3] for i in pool) if exterior else 0)
    if peak:
        # Count all active vertices here, including those never erased.
        d = max(d for d in range(7) if
                sum(m for i,m in hosts if i[0] and i[2]-i[3]<d)<q)
        last = max(last, 16+4*d)
    L = min(k,(s-q-k)//11)
    T = min(k,(s-q-k)//(q-1))
    budget = base['sigma'] + h*L + max(0,h+8-beta)*T
    rsum = sum(base['thresholds'])
    lower = (4*C-16)*k + 2*rsum - 2*budget + last
    upper = sum((i[1]+2*i[2])*m for i,m in hosts) - sum(i[1]*m for i,m in terms)
    return dict(rsum=rsum,budget=budget,last=last,lower=lower,upper=upper,
                rejected=base['rejected'] or lower>upper)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("files",nargs="*",type=Path)
    parser.add_argument("--distinct",action="store_true",help="include distinct-choice tests")
    parser.add_argument("--payment",action="store_true",help="check the score payment bound")
    parser.add_argument("--max-excess",action="store_true",help="bound discounts by root excess")
    parser.add_argument("--exterior",action="store_true",help="retain exterior bare edges at the last step")
    parser.add_argument("--peak",action="store_true",help="use the terminal live-set count")
    parser.add_argument("--inactive-budget",action="store_true",help="price deleted exterior contacts (paper)")
    parser.add_argument("--positive",action="store_true",help="restrict the tested thresholds to r >= 1")
    parser.add_argument("--no-parity",action="store_true")
    parser.add_argument("--one-pass",action="store_true")
    parser.add_argument("--host-only",action="store_true",help="ignore optional deletion histogram")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    for path in args.files or [here/"residual.json",here/"integral.json"]:
        data = json.loads(path.read_text())
        for p in data if isinstance(data,list) else [data]:
            options = dict(signed=not args.positive, parity=not args.no_parity,
                           iterate=not args.one_pass, use_D=not args.host_only,
                           inactive_budget=args.inactive_budget)
            result = variable(p, **options)
            if args.distinct:
                result["distinct"] = distinct(p, **options)
            if args.payment or args.max_excess or args.exterior or args.peak:
                result["payment"] = schedule_payment(
                    p, max_excess=args.max_excess, exterior=args.exterior, peak=args.peak, **options)
            result["rejected_any"] = result["rejected"] or any(
                result[key]["rejected"] for key in ("distinct","payment") if key in result)
            print(path.name, p["params"][:4], p["s"], p["k"],result)


if __name__=="__main__":
    main()
