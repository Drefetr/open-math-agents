"""Deterministic projected checks for the referee report. No project imports."""
from itertools import combinations, product
from functools import cache

Q = 1009
PACK = range(1, 6)
# One bit per decoy on one psi line. Forbid consecutive packets, incl wrap.
LOCAL = [i for i in range(32) if not (i & ((i << 1 | i >> 4) & 31))]
# psi = x+y, phi = x+z, chi = y+z plus the same 1007 zero coordinates.
# Each line is recorded by its zero point and step axis.
PHI = ((0, 400, 0), 0)
CHI = ((400, 0, 0), 2)
RIVALS = ((PHI, 2), (PHI, 5), (CHI, 3))
W = set(range(-5, 6)) | set(range(51, 244))
T = set(range(350, 361))


def point(line, t):
    origin, axis = line
    return tuple((c + (t if i == axis else 0)) % Q for i, c in enumerate(origin))


def certify(cells, off_e, off_o):
    """Compute exact hole deficit on the induced grid of these indices.

    Return a matching upper bound on occupied points, verified sharp by
    constructing an equally large independent set from alternating paths.
    """
    assert off_e <= cells and off_o <= cells
    E, O = cells - off_e, cells - off_o
    adj = {u: ({u} | {point((u, i), 1) for i in range(3)}) & O for u in E}
    mate = {}

    def grow(u, seen):
        # Try an unused vertical edge first.
        if u in adj[u] and u not in mate:
            mate[u] = u
            return True
        for v in sorted(adj[u]):
            if v in seen:
                continue
            seen.add(v)
            if v not in mate or grow(mate[v], seen):
                mate[v] = u
                return True
        return False

    for u in sorted(E):
        grow(u, set())
    assert len(set(mate.values())) == len(mate)
    assert all(v in adj[u] for v, u in mate.items())
    ie = E - set(mate.values())
    queue = list(ie)
    while queue:
        for v in adj[queue.pop()]:
            u = mate[v]
            if u not in ie:
                queue.append(u)
                ie.add(u)
    io = O - {v for u in ie for v in adj[u]}
    assert all(adj[u].isdisjoint(io) for u in ie)
    assert len(ie) + len(io) == len(E) + len(O) - len(mate)
    return len(cells) - len(ie) - len(io)


@cache
def deficit(short, offset, mask, trig, rivals):
    # One main line, two remote charge strips. offset=400 makes phi
    # collinear with psi, offset=0 puts the chi centre on the psi line.
    psi = ((-offset % Q, offset, 0), 0)
    windows = {point(psi, t) for t in W | T}
    remote = {point(line, t) for line in (PHI, CHI) for t in range(-5, 6)}
    assert all(395 <= (x+y) % Q <= 405 for x, y, z in remote)
    assert windows.isdisjoint(remote) and len(windows) == len(W) + len(T)
    e, o = set(), set()

    def pressure(line, j):
        e.add(point(line, j))
        o.add(point(line, -j))

    for j in PACK:
        if mask & (1 << (j - 1)):
            pressure(psi, j)
            for cut in range(1, 5):
                for rep in range(5):
                    if short and (rep or cut not in (2, 4)):
                        continue
                    t = 50 + 52*(cut-1) + 8*rep + j
                    (o if j <= cut else e).add(point(psi, t))
    if trig & 1:
        o.add(point(psi, 350))
    if trig & 2:
        e.add(point(psi, 360))
    for i, (line, j) in enumerate(RIVALS):
        if rivals >> i & 1:
            pressure(line, j)
    return certify(windows | remote, e, o)


def strips():
    assert len(LOCAL) == 11
    count = 0
    for short, offset, mask, trig, rivals in product(
            (False, True), (0, 400), LOCAL, range(4), range(8)):
        # The three tests are independent even when a rival runs parallel
        # to the main direction. This includes some unused combinations.
        d = deficit(short, offset, mask, trig, rivals)
        assert d >= mask.bit_count() + (trig == 3) + bool(rivals)
        count += 1
    print("Grid strip matching and independent witnesses", count)
    print("Single-copy deficits (psi packets 1,3 and both triggers), rivals 0..7")
    for short in (False, True):
        print("short" if short else "original",
              [deficit(short, 400, 5, 3, r) for r in range(8)])


def schedules():
    # All nonempty lists of receiving copies for three rival decoys.
    # Hall is tested by direct injections. Then use the actual graph
    # deficits with ALL assigned contacts, never select an injection.
    good = bad = tests = 0
    for lists in product(range(1, 8), repeat=3):
        can_pay = any(len(set(f)) == 3 and all(lists[i] >> c & 1
                      for i, c in enumerate(f)) for f in product(range(3), repeat=3))
        received = [sum(1 << i for i in range(3) if lists[i] >> c & 1)
                    for c in range(3)]
        if not can_pay:
            bad += 1
            continue
        good += 1
        for short in (False, True):
            reserve = deficit(short, 400, 5, 3, 0) - 2
            by_copy = [[deficit(short, off, m, 0, r) - m.bit_count()
                        for m in LOCAL] for off, r in zip((0, 400, 0), received)]
            for a, b, c in product(*by_copy):
                assert reserve + a + b + c >= 1 + len(RIVALS)
                tests += 1
    print("Three rival lists, Hall / deficient / joint tests", good, bad, tests)
    # Only the charged strips, no local contacts in the rivals' home copies.
    # Two phi intervals now use the very same copy. A single hole pays both.
    loss = [deficit(False, 0, 0, 0, r) for r in (3, 4, 0)]
    assert loss == [1, 1, 0]
    print("Negative control lists [1,1,2] as bit masks, deficits", loss)


def slots():
    # One C5 per slot and number. Its independent subsets have sizes 0,1,2.
    # Exhaust the resulting occupancy counts, including every slot state.
    for k in (1, 2, 3):
        l = k+1
        cells = list(product(range(l), range(k)))
        tests = 0
        best = [-10**6]*(l+1)
        for pop in product(range(3), repeat=len(cells)):
            rows = [sum(pop[i*k:i*k+k]) for i in range(l)]
            cols = [sum(pop[j::k]) for j in range(k)]
            # All selected alternatives are nonadjacent. Same-cell
            # pairs were counted in both row and column pair counts.
            pairs = (sum(n*(n-1)//2 for n in rows+cols) - pop.count(2))
            # For fixed v the worst choice leaves the v heaviest rows vacant.
            occupied = sorted(rows)
            for v in range(l+1):
                gain = sum(rows) - pairs - sum(occupied[:l-v])
                best[v] = max(best[v], gain)
                assert gain <= min(v, k)
                tests += 1
        assert best == [min(v, k) for v in range(l+1)]
        print("k, occupancy tests, maximum refunds by vacancies", k, tests, best)
    # A touched parity disables the trigger seeing the OTHER parity.
    # Bits 1,2 mean E,O respectively. Trigger bits 1,2 touch O,E.
    for touched, active in product(range(4), repeat=2):
        if active == 3 or (active & touched):
            continue
        allowed = [p for p in (1, 2) if not (p & touched or (3-p) & active)]
        assert allowed or (touched == 3 and not active)
    for k in (1, 2, 3, 4):
        l = k+1
        # Collapse any forbidden alternative to a spoiled cell. All cell
        # sets of cost <= k-v are allowed, including unrealizable ones.
        cases = 0
        for v in range(k+1):
            for vacant in combinations(range(l), v):
                for size in range(k-v+1):
                    for bad in combinations(list(product(range(l), range(k))), size):
                        used = set()
                        for i in vacant:
                            p = next(p for p in range(k) if p not in used and (i,p) not in bad)
                            used.add(p)
                        cases += 1
        print("k, one-cycle vacancy schedules", k, cases)


def masks():
    sites = "xyzuvwt"
    edges = "xy yz xv zv yt uv vw wt tu".split()
    free = [set(g) for n in range(8) for g in combinations(sites, n)
            if all(not set(e) <= set(g) for e in edges)]
    assert len(free) == 27
    tests = 0
    for case in ("upper", "exact"):
        for loss in range(2 if case == "upper" else 3):
            for bits in product((0, 1), repeat=7):
                hits = {s for s, b in zip(sites, bits) if b}
                if bits[3] != bits[5]:
                    continue
                if case == "upper":
                    if not set("uwt") <= hits or (loss == 0 and
                            (hits.isdisjoint("xz") or hits.isdisjoint("yv"))):
                        continue
                else:
                    if "t" in hits or "u" not in hits or bits[1] != bits[4]:
                        continue
                    if loss == 0 and not set("xzyv") <= hits:
                        continue
                    if loss == 1 and hits.isdisjoint("xz"):
                        continue
                for mask in free:
                    if case == "upper" and len(mask) == 4:
                        continue
                    assert len(mask) <= loss+1 or not mask.isdisjoint(hits)
                    tests += 1
    print("Upper and exact site-mask comparisons", tests)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    strips()
    schedules()
    slots()
    masks()
