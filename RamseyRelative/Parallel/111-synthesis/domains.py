"""Independent integer checks of the domain bounds used in 111.

Inputs are the paper inequalities of 104 and 111. No graph/signing search
or assumptions about numerical Ramsey records enter this calculation.
Run with Python 3, assertions enabled.
"""
from fractions import Fraction
from itertools import combinations_with_replacement


def edge_floors():
    """Minimize over every nondecreasing tuple of degrees, through rank six."""
    rows = [[0]]
    for rank in range(1, 7):
        prev = rows[-1]
        row = [0]
        for z in range(1, len(prev) + rank + 2):
            allowed = range(max(0, z-len(prev)), min(rank, z-1)+1)
            cost = {d: d*d + prev[z-1-d] for d in allowed}
            totals = (sum(deg) for deg in combinations_with_replacement(allowed, z)
                      if z*sum(deg) >= 2*sum(map(cost.get, deg)))
            result = min((v//2 for v in totals if v % 2 == 0), default=None)
            if result is None:
                break
            row.append(result)
        rows.append(row)
    assert [len(t)-1 for t in rows] == [0, 2, 5, 8, 13, 18, 23]
    return rows


def small_caps(floors):
    # 104 (2)-(5). The J table is the corrected simultaneous bound on ell+z.
    joint = [[0], [4, 4], [13, 10, 10], [26, 20, 18, 16], [46, 36, 31, 27, 26]]
    for r, cutoff, A, slope in [(10, 37, 320, 44), (11, 49, 408, 36), (12, 60, 512, 42)]:
        for h in range(8, r+1):
            if r == 12:
                assert h*(12-h) + len(floors[12-h])-1 <= 45-10*(h-8)
            for b, joint_bound in enumerate(joint[r-h]):
                # Degree r is worst, at fixed h and b.
                lhs = 8+2*(1+2*r-h)*h+4*joint_bound+4*h*b+slope*(h-8)
                assert lhs <= A
                if r == 12 and h+b < r:
                    assert lhs < A
        for k in range(r+1):
            pure = 8*k-max(0, 16*k-2*r)
            assert pure <= 6*k+2*(k == 1)
            for q in range(19, A//8+1):
                cap = 2*(max(q, 21)+max(0, 9*k-q))
                assert 3*max(6*k, pure) <= cap
        survivors = {}
        # Increasing E tightens every constraint. Use its least allowed even value.
        for n in range(cutoff, A//8+1):
            for q in range(19, n+1):
                e = max(16, 2*(q//3+1)) if q <= 27 else 16
                if r == 12 and q*(n-q)+10*e > 45*q:
                    continue
                d = ((A-8*n)*q-slope*e)//4
                demand = 3*((4*n-2*r*r+4*r+12)*q+11*e)
                if d >= 0 and demand <= 2*(max(q, 21)*(n-q)+d):
                    survivors[n, q] = e
        if r < 12:
            assert not survivors
        else:
            assert sorted(survivors) == [(60, q) for q in range(23, 39)]
            sixty(survivors)


def sixty(cases):
    """Separate (6), (8), (9) by multipliers and single exterior-point prices."""
    certificates = []
    for (_, q), e in cases.items():
        for g in (0, 1, 4):  # least G in each regime for (7)
            minimum = 15*e//2-2*q+2*g
            for t in (2, 3, 4):
                nu = min(9, 9*(t+1)-q)
                if nu <= 0:
                    continue
                limit = (32*q-42*e-(g > 0))//(4*nu)
                # Each price is a triple (contribution to (8) on moving X
                # left, contribution to A_H+P_1, contribution to X).
                prices = []
                for b in (10, 11, 12):  # b=10 includes every lower bare degree
                    for k in range(b+1):
                        counted = b >= 11
                        single = b == 12 and k == 1
                        saving = max(2*(k == 0), (k <= 2)*(1+(g == 0)),
                                     (k == 3)*(g <= 3))
                        if b == 12:
                            assert saving + (13-t)*single <= 16-k-t
                        loss = max(0, k-t)
                        charge = counted*(2*q-28-11*t+t*k+saving)+(13-t)*single
                        prices.append((charge-(11-t)*loss, counted*k+single, loss))
                # Add lambda*(6) and mu*(X-limit) to (8), both oriented <=0.
                # lambda >= 2 pays 6L. The two integer multipliers below
                # represent twelfths. Only a strictly positive lower bound
                # certifies a contradiction, so the search may be incomplete.
                found = None
                for lam in range(24, 61):
                    for mu in range(12*(11-t), 12*(14-t)+1):
                        point = min(12*c-lam*a+mu*x for c, a, x in prices)
                        margin = lam*minimum-mu*limit+(60-q)*point
                        if margin > 0:
                            found = q, g, t, lam, mu, margin
                            break
                    if found:
                        break
                if found:
                    certificates.append(found)
                    break
            else:
                raise AssertionError((q, e, g))
    assert len(certificates) == 48
    print("60 excluded by", len(certificates), "strict multiplier certificates",
          "with minimum scaled margin", min(c[-1] for c in certificates))


def projection(floors, r, sharpen=False):
    """Compare the two assignments in 104 Thirteen (13) and 111 at 14."""
    # At 13 use the upper bounds from 104. At 14 the independent set
    # ceiling for unhit points is increased by at most 15 per step after 4.
    B = [[0], [3, 2], [9, 6, 5], [19, 13, 10, 9],
         [34, 24, 19, 15, 13], [45, 40, 31, 27, 21, 19]]
    unhit = [0, 3, 8, 17, 31, 46, 61]
    maxima = []
    for h in range(8, r+1):
        s = r-h
        best = 0
        for b in range(s+1):
            ell = B[s][b] if r == 13 else b + b*(2*s-b+1)//2 + unhit[s-b]
            if sharpen and b == s and s >= 4:
                # Equality in the bare star count forces a forbidden clique
                # on the private leaves, as in 104 Thirteen section 2.
                ell -= 1
            for z in range(b, min(ell+1, len(floors[s]))):
                fixed = (4*h-2*r)*z+4*floors[s][z]+2*b-(s+1)*(s+2)*h
                for H in range((r-8)*h+1):
                    # The coefficient of ell stays positive in both branches.
                    X = fixed + s*(H + (ell-z if r == 13 else 0))
                    charge = 8+2*(2*r+1-h)*h+4*(ell+z+h*b)
                    if r == 13:
                        charge += 6*(s-b)+Fraction(9*(H-h*b), 10)
                        # For D_v nonnegative, 2T >= 2 max(X,0)/(s+4)+3 D_v/2
                        # follows by combining T >= 2D_v and (s+4)T >= X+8D_v.
                        assert 3*(s+4) <= 32
                    else:
                        charge += H-h*b
                    best = max(best, charge-Fraction(2*max(X, 0), s+4))
        if r == 13:
            assert 8*best <= 4748-255*(h-8)
        elif sharpen:
            assert 4*best <= 2821-128*(h-8)
        else:
            assert 2*best <= 1419-64*(h-8)
        maxima.append(str(best))
    print("rank", r, "integral parameter maxima", ", ".join(maxima))


def seventy_two(floors):
    # 104 Thirteen (15)-(18). Use the paper's exceptional (12,3) saving.
    for d in range(8, 14):
        price = max(4+20*d+d*(len(floors[14-d-j])-1)+32*j
                    for j in range(14-d))
        assert price <= 290+16*(13-d)
    for b, zeros in zip(range(10, 14), [17, 8, 3, 0]):
        for k in range(b+1):
            allowance = 22 if (b, k) == (12, 3) else 2*zeros+(14-b)*(b-k)
            assert 2*(b-9)*k <= 2*k+8+max(0, 16*k-2*allowance)
    possible = []
    for n in range(72, 4748//64+1):
        for q in range(19, n+1):
            exterior = n-q
            # Minimize E, then minimize K subject to (18), dropping U in (14).
            e = 16
            budget = (4748-64*n)*q-255*e
            least = max(0, ((4*n-274)*q+11*e-8*exterior+1)//2)
            if budget < 0 or least > min(5*q-e, 13*exterior):
                continue
            possible.append((n, q, least))
            # Discrete convexity of (9k-q)_+ minimizes D for balanced loads.
            k, rem = divmod(least, exterior)
            repeat = (exterior-rem)*max(0, 9*k-q)+rem*max(0, 9*(k+1)-q)
            assert 12*repeat > budget
    assert possible == [(72, 30, 130)]
    print("72 excluded after minimum contact test at", possible[0])


def eighty_eight():
    # 8Nq+32E <= (1419/2)q and q<=N. Positive E forces N<=88.
    assert 1419//16 == 88
    assert (1419-16*88)*88 < 64*16
    print("88 excluded by rank 14 projection and E >= 16")


def eighty_seven():
    # Reverse paths begin with a bare edge into N(v), so their source
    # cannot be an added point of any maximal extension of N(v).
    prices = []
    for b in range(15):
        vals = []
        for d in range(b, 15):
            if d-b == 1:
                continue
            for k in range(b+1):
                paid = k*max(0, d+b-20)
                if b >= 11:
                    zeros = (17, 8, 3, 0)[b-11]
                    paid -= max(0, 16*k-4*zeros-2*(15-b)*b)
                vals.append(paid)
        prices.append(max(vals))
    assert max(prices[:11]) <= 40 and prices[11:] == [46, 36, 24, 12]
    lower = (128*16+36)//(2821-32*87)
    upper = (46*87-11*16)//(4*87-324+46)
    assert lower > upper
    print("87 excluded by incompatible support bounds", lower, upper)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    floors = edge_floors()
    small_caps(floors)
    projection(floors, 13)
    seventy_two(floors)
    projection(floors, 14)
    eighty_eight()
    projection(floors, 14, sharpen=True)
    eighty_seven()
