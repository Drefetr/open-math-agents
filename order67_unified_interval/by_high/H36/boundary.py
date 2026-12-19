"""H=36. Exterior marked incidences and weighted greedy deletion. See README.md."""
from functools import cache
import hashlib
import importlib.util
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[2]
src = root / "inactive_recurrence/round5"
files = {
    src / "Peeling.py": "d9413fbfa83915762572e9609cb2cbe4d93689498ce5023ff7f94fe656c6646b",
    src.parent / "closure43/mixed_rank.py": "364f3d35bba42ae4b6c2e12056cb18aca2c89f03fb1fc77b8b2f56f91999946e",
    root / "active_contacts/deletion_rows.py": "efd180167d1a16eaaf7fddf6d8b4abab4f444e28e65984fbfe9cab1e376240c4",
}


def read(name, path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == files[path]
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


peel = read("exterior_peel", src / "Peeling.py")
rows = read("exterior_phi", root / "active_contacts/deletion_rows.py")


@cache
def verify_inputs():
    for path, digest in files.items():
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
    peel.verify_small()
    peel.verify_dense()
    for j in range(1, 5):
        g = rows.phi(j)
        n = 67-j
        f = [2*(i*i + rows.F12[n-1-i-41])-n*i for i in range(14)]
        assert all(g[i+k] <= f[i]+f[k] for i in range(14) for k in range(14))
        assert all(g[w-1] >= g[w] for w in range(1, 27))
        assert all(g[w-1]+g[w+1] >= 2*g[w] for w in range(1, 26))
    return True


@cache
def boundary_tables(r, m, c):
    """Allowed (inactive marked sum S, mixed marked sum T) on a fixed cut."""
    assert 0 <= r <= 4 and 0 <= m <= 15
    n = r+m
    if c < 0 or c > 13*r+7*m:
        return ()
    # Marked cut of the full positive exterior and both of its classes.
    cap = peel.dense_cap(n, c)
    demand = peel.floor(n, r, c)
    if demand > 2*(c+cap):
        return ()
    ans = set()
    for im in range(r*m+1):
        for ai in range(max(0, c+im-7*m), min(c, 13*r-im)+1):
            ci, cm = ai+im, c-ai+im
            if m and cm < 3*m+2:
                continue
            ds = peel.floor(r, r, ci)-ci
            dt = peel.floor(m, 0, cm)-cm
            for ii in range(peel.dense_cap(r, ci)+1):
                S = ci+2*ii
                if not max(5*r, ds) <= S <= 13*r:
                    continue
                for mm in range(min(peel.dense_cap(m, cm), cap-im-ii)+1):
                    T = cm+2*mm
                    if max(5*m, dt, demand-c-S) <= T <= 7*m:
                        ans.add((S, T))
    return tuple(sorted(ans))


@cache
def deleted(a, j, wa):
    """Minimise the sum of the successive maximum active weights."""
    def search(i, first, cap, total):
        if i == j:
            return total
        q = 27+(j-1-i)
        bound = max(8, -((2*total+(a-i-q)*first-wa)//q))
        return min((search(i+1, first, w, total+w)
                    for w in range(bound, cap+1)), default=999)
    return min(search(1, w, w, w) for w in range(-(-wa//a),19))


def convex(j, count, width):
    if not count:
        assert not width
        return 0
    q, r = divmod(width, count)
    g = rows.phi(j)
    return (count-r)*g[q]+(r*g[q+1] if r else 0)


@cache
def score(a, wa, j, X, m, S, T):
    """Lower bound on the terminal comparison sum, positive excludes."""
    r = 31-a
    y = 36-m
    # Unavoidable loss by total ordinary degree parity.
    # Active ordinary degree sum is 13a-u_actual. The caller accounts
    # for its parity by selecting the correct entry from this tuple.
    L = deleted(a, j, wa)
    if L == 999:
        return (1, 1)
    A = wa-L-8*j
    I = min(10*r+S, 26*r-S)
    M = 26*m-T
    Y = 18*y+2*X-L+8*j
    assert A <= 18*(a-j) and I <= 18*r and M <= 21*m and Y-2 >= 21*y
    part = convex(j,a-j,A)+convex(j,r,I)+convex(j,m,M)
    return tuple(part+convex(j,y,Y-p) for p in (0,2))


def allows_st(a, E, D, e, j, X, m, c, S, T):
    if not (0 <= c <= D-e and 0 <= m <= 36-(X+3)//4):
        return False
    r = 31-a
    if (S,T) not in boundary_tables(r,m,c):
        return False
    wa = 18*a-2*D+e+c
    parity = (13*a-(D-e-c)+min(S+5*r,13*r)+13*m+9*(36-m)+X) % 2
    return score(a,wa,j,X,m,S,T)[parity] <= 0


@cache
def allows(a, E, D, e, j, X, m, c):
    if not (0 <= c <= D-e and 0 <= m <= 36-(X+3)//4):
        return False
    return any(allows_st(a,E,D,e,j,X,m,c,S,T)
               for S,T in boundary_tables(31-a,m,c))
