"""Finite dynamic-programme check for the tight z=0 branch at m=94.

This checks the local minimum-slack degree-excess bookkeeping used in
Order67SaturationNotes.md.  It does not prove tightness of the loss inequality
and does not resolve E=84 or the strict-loss z=0 branch.
"""
from functools import lru_cache

TBL = {
    8: {0: 0, 1: 5, 2: 10, 3: 0, 4: 5, 5: 10, 6: 15, 7: 20, 8: 25, 9: 30, 10: 35},
    9: {0: 0, 1: 5, 2: 10, 3: 15, 4: 5, 5: 10, 6: 15, 7: 20, 8: 25, 9: 30, 10: 35},
    10: {0: 0, 1: 5, 2: 10, 3: 15, 4: 20, 5: 25, 6: 15, 7: 20, 8: 25, 9: 30},
}

def mval(d, e):
    if (d == 8 and e <= 2) or (d == 9 and e <= 3) or (d == 10 and e <= 5):
        return e
    return e + 1

def phi(d, e):
    if (d == 8 and e <= 2) or (d == 9 and e <= 3) or (d == 10 and e <= 5):
        return e
    return e - (3 if d == 8 else 4 if d == 9 else 6)

def l8(d, e):
    if d == 8 and e >= 3:
        return e - 2
    if d == 9 and e >= 4:
        return e - 1
    if d == 10 and e >= 6:
        return e - 1
    return 0

def class_states(d, count, total_cap=40):
    # map (excess, slack) -> set of (sum_m, phi_sum, l8_sum)
    states = {(0, 0): {(0, 0, 0)}}
    for _ in range(count):
        nxt = {}
        for (ex, sl), vals in states.items():
            for e, s in TBL[d].items():
                if ex + e > total_cap:
                    continue
                key = (ex + e, sl + s)
                out = nxt.setdefault(key, set())
                for m, ph, l in vals:
                    out.add((m + mval(d, e), ph + phi(d, e), l + l8(d, e)))
        states = nxt
    return states

def main():
    for a in range(1, 11):
        b, f = 22 - 2*a, a - 1
        total_ex, opt_slack = 31 - a, 50 - 5*a
        s8 = class_states(8, a)
        s9 = class_states(9, b)
        s10 = class_states(10, f)
        stats = set()
        for (e8, sl8), v8 in s8.items():
            for (e9, sl9), v9 in s9.items():
                e10, sl10 = total_ex - e8 - e9, opt_slack - sl8 - sl9
                if (e10, sl10) not in s10:
                    continue
                for x in v8:
                    for y in v9:
                        for z in s10[(e10, sl10)]:
                            stats.add((x[0] + y[0] + z[0],
                                       x[1] + y[1] + z[1],
                                       x[2] + y[2] + z[2]))
        pmin = max(0, (12*a + 4*b - 95 + 2) // 3)
        survivors = []
        for sm, ph, l in stats:
            p = 39 - sm
            if p < pmin or p > min(5*a, (5*a + 4*b) // 2):
                continue
            # minimum degree-8 exceptional incidence given p
            max_avail = 5*a - (p + max(0, p - 4*b))
            if ph >= max(0, 3*f - 7) and l <= max_avail:
                survivors.append((p, ph, l, max_avail))
        print(f"a={a} b={b} f={f} tight-saturation survivors={sorted(set(survivors))}")

if __name__ == "__main__":
    main()
