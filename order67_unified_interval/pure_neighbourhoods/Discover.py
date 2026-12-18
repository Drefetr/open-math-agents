"""Optional price search. Requires NumPy and SciPy. Replay uses neither."""
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from Families import profiles, column, rhs, eligible, baseline, objectives

UNIT = 10**7
LABS = list(profiles())


def search(A, R, target):
    # Dual has unrestricted first nine prices, all other prices nonpositive.
    bounds = [(None,None)]*9 + [(None,0)]*(len(R)-9)
    if target is None:
        result = linprog(np.zeros(len(R)), np.vstack([-A,R]),
                         np.r_[np.zeros(len(A)), -1.0], bounds=bounds)
        assert result.success, result.message
        target = np.zeros(len(A), dtype=np.int64)
    else:
        result = linprog(R, -A, -target, bounds=bounds)
        if not result.success:
            return None
    prices = np.rint(UNIT*result.x).astype(np.int64)
    # Each column belongs to one of two population classes.
    delta = max(0, int(max(UNIT*target-A@prices)))
    prices[:2] += delta
    assert min(A@prices-UNIT*target)>=0 and max(prices[9:])<=0
    return [[i,int(v)] for i,v in enumerate(prices) if v]


def one(H):
    A = np.array([column(H,0,l) for l in LABS])
    B = np.array([column(H,1,l) for l in LABS])-A
    C = np.array([objectives(l) for l in LABS])
    data = []
    for N in range(H+1):
        mask = [eligible(l,N) for l in LABS]
        rows = (A+N*B)[mask]
        # Only the low-endpoint tails are not affine in N.
        for j in range(13):
            rows[:,72+j] = [r*max(0,s-j)-(b<=5)*max(0,N-s-b*j)
                            for (b,r,s,u),use in zip(LABS,mask) if use]
        R = np.array(rhs(H,N,*baseline(H)))
        prices = []
        for target in C[mask].T:
            y = search(rows,R,target)
            if y is None:
                assert not prices
                break
            prices.append(y)
        if not prices:
            prices = [search(rows,R,None)]
        if len(prices) == 4:
            for E in (24, 34, 44, 54):
                if H == 43 and E > 24:
                    break
                internal = 24-E if H == 43 else 5*(67-H)-E
                offered = search(rows, np.array(rhs(H,N,E,internal,67-H)), C[mask,0])
                if offered is not None and offered not in prices:
                    prices.append(offered)
        data.append(prices)
    print(H, sum(len(x) > 1 for x in data), flush=True)
    return data


if __name__ == '__main__':
    with ProcessPoolExecutor(4) as pool:
        data = list(pool.map(one, range(33,44)))
    Path(__file__).with_name('Prices.json').write_text(
        json.dumps(data, separators=(',',':'))+'\n')
