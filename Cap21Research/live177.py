"""Solver-free replay of terminal-live labels at the order-177 obstruction cell."""
import re
from fractions import Fraction
from functools import lru_cache

from paired177 import CELL, ROOT, attach, check, read, tag_list

DEN = 4
HEIGHT = CELL[2] + 2*(21-8)


def pinned():
    path = ROOT / "lean/Seven177.lean"
    rows = attach(list(read(path, "Seven177Hosts")), tag_list(path, "Seven177Tags"))
    _, _, (slack, crossing, _, _, rounded), _ = check(rows, DEN)
    assert slack == 0 and rounded == crossing == 7
    width = eligible = forced = links = used = 0
    for n, role, (m, b, a, q, e, _, i, j) in rows:
        if role == "last":
            links += n*(8+e)
        if role != "stay":
            continue
        width += n*(i+j <= m+2*min(b, HEIGHT//2))
        # With zero slack and tight crossing, every loss must be minimal.
        loss = next(t for t in range(a+1) if i+j-(m-q)-2*(b-t) >= 7)
        used += n*loss
        if 2*(b-loss) <= HEIGHT:
            eligible += n
            forced += n*(i+j-(m-q)-2*(b-loss) == 7)
    assert used == crossing
    limit = eligible-forced+min(forced, links)
    assert (width, eligible, forced, links, limit) == (69, 64, 52, 32, 44)
    print(f"Pinned 177, width {width}, tight losses {eligible}, need final contact {forced}, "
          f"available contacts {links}, live bound {limit} of {19*DEN}.")


def archived(source="Live177", name="Live177", *, hosts_from=None):
    """Read attached rows, optionally reusing another assignment's host list."""
    path = ROOT / f"lean/{source}.lean"
    host_file, host_name = hosts_from or (source, name)
    hosts = list(read(ROOT / f"lean/{host_file}.lean", host_name+"Hosts"))
    block = path.read_text().split(f"def {name}Entries : Entries := [\n")[1].split("]")[0]
    tags, labels = [], []
    for line in block.split(",\n"):
        pattern = r"  \(⟨(\d+),(\d+),(\d+),(\d+)⟩,⟨(\d+),(\d+),(\d+),(\d+)⟩\)"
        data = tuple(map(int, re.fullmatch(pattern, line).groups()))
        tags.append(data[:4])
        labels.append(data[4:])
    rows = attach(hosts, tags)
    return [(*row, labels[i] if i < len(tags) else (0, 0, 0, 0)) for i, row in enumerate(rows)]


@lru_cache(maxsize=1)
def _checked_hosts(hosts, den):
    """The threshold sweeps reuse one immutable host assignment."""
    sides, scores, seven, payment = check(hosts, den)
    return tuple(sides), tuple(scores), seven, payment


def verify(rows, den=DEN):
    hosts = tuple((n, role, tuple(d)) for n, role, d, _ in rows)
    sides, scores, seven, payment = _checked_hosts(hosts, den)
    slack, crossing, *_ = seven
    used = gap = live = links = extra = final = 0
    for count, role, (m, b, a, q, e, _, i, j), (loss, on, link, surplus) in rows:
        if role == "last":
            final += count*e
        if role != "stay":
            assert not any((loss, on, link, surplus))
            continue
        bare = b-loss
        w = i+j-(m-q)-2*bare
        assert 0 <= loss <= a and 0 <= w <= q-link
        assert on in (0, 1) and link in (0, 1) and surplus >= 0
        if on:
            assert 8+surplus <= w+link and 3*surplus+2*bare <= HEIGHT
        else:
            assert link == surplus == 0
        used += count*loss
        gap += count*max(0, 7-w)
        live += count*on
        links += count*link
        extra += count*surplus
    assert used == crossing and 2*gap <= slack
    assert live >= 19*den and links == 8*den+final and extra+final >= 16*den
    return list(sides), list(scores), seven, payment, (used, gap, live, links, extra, final)


def intrinsic_counts(rows, den=DEN):
    """Include the last vertex once per copy in the degree histogram."""
    assert HEIGHT <= 6
    degrees = [0, 0, 0]
    contacts = [0, 0, 0]
    last = 0
    for count, role, data, (_, on, link, extra) in rows:
        if role == "last":
            last += count*data[4]
            degrees[data[4]] += count
        elif on:
            degrees[extra] += count
            contacts[extra] += count*link
    n = sum(degrees)
    energy = degrees[1]+2*degrees[2]
    assert sum(contacts) == 8*den+last
    return degrees, contacts, (n, energy, last, contacts[2],
                               2*energy+n, contacts[2]+n-den+4*last)


def client_counts(rows, den=DEN):
    degrees, contacts, (n, _, last, _, _, _) = intrinsic_counts(rows, den)
    return degrees[2]+2*(n-den)+3*last-contacts[0], 41*den


def clients():
    old = client_counts(archived("Intrinsic177", "Sharp177"))
    assert old == (156, 164) and old[0] < old[1]
    rows = archived("Client177", "Client177")
    result = verify(rows)
    assert result == ([8484, 8500], [114, 0], (0, 2, 0, 0, 0), (1290, 1290),
                      (2, 0, 76, 32, 80, 0))
    degrees, contacts, report = intrinsic_counts(rows)
    assert (degrees, contacts) == ([16, 48, 16], [4, 12, 16])
    assert report == (80, 80, 0, 16, 240, 92)
    assert report[4] == 60*DEN and report[5] == 23*DEN
    new = client_counts(rows)
    assert new == (164, 164) and new[0] == new[1]
    print(f"Clients 177, denominator {DEN}, previous {old[0]} of {old[1]}, "
          f"new {new[0]} of {new[1]}, degrees {degrees}, contacts {contacts}, "
          f"side sums {result[0]}, comparisons {result[1]}.")

    rows = archived("Client177", "Slack177")
    result = verify(rows)
    assert result == ([8484, 8532], [26, 3608], (2, 6, 0, 13, 7), (1293, 1294),
                      (6, 1, 76, 32, 81, 0))
    degrees, contacts, report = intrinsic_counts(rows)
    assert (degrees, contacts) == ([16, 47, 17], [4, 11, 17])
    assert report == (80, 81, 0, 17, 242, 93)
    slack = client_counts(rows)
    assert slack == (165, 164)
    assert report[4] > 60*DEN and report[5] > 23*DEN and slack[0] > slack[1]
    print(f"Slack 177, density {report[4]} of {60*DEN}, contact {report[5]} of {23*DEN}, "
          f"clients {slack[0]} of {slack[1]}, degrees {degrees}, contacts {contacts}, "
          f"side sums {result[0]}, comparisons {result[1]}.")


def link_score(rows, den=DEN):
    degrees, contacts, (n, _, z, _, _, _) = intrinsic_counts(rows, den)
    return 2*degrees[2]+3*(n-den)+8*z-contacts[0]


def links():
    old = [link_score(archived("Client177", name)) for name in ("Client177", "Slack177")]
    assert old == [256, 258] and max(old) < 65*DEN
    print(f"Link 177, previous scores {old}, target {65*DEN}.")
    for name, data, deg, adj, totals, client, score in [
        ("Link177", ([8504, 8490], [142, 64], (6, 6, 0, 14, 8), (1299, 1302),
                     (6, 3, 76, 32, 80, 0)), [16, 48, 16], [0, 16, 16],
         (80, 80, 0, 16, 240, 92), 168, 260),
        ("LinkSlack177", ([8502, 8488], [50, 26], (0, 5, 0, 1, 1), (1290, 1290),
                          (5, 0, 76, 32, 81, 0)), [16, 47, 17], [0, 15, 17],
         (80, 81, 0, 17, 242, 93), 169, 262),
    ]:
        rows = archived("Link177", name)
        assert verify(rows) == data
        assert intrinsic_counts(rows) == (deg, adj, totals)
        assert totals[4] >= 60*DEN and totals[5] >= 23*DEN
        assert client_counts(rows) == (client, 41*DEN) and client >= 41*DEN
        assert link_score(rows) == score >= 65*DEN
        assert [n for n, role, _, _ in rows if role == "last"] == [DEN]
        if name == "Link177":
            assert all(n % DEN == 0 for n, _, _, u in rows if u[1])
        print(f"{name}, score {score}, degrees {deg}, contacts {adj}, "
              f"side sums {data[0]}, comparisons {data[1]}.")


def incidence_score(rows, den=DEN):
    degrees, _, (n, energy, *_) = intrinsic_counts(rows, den)
    return energy+12*degrees[2]+16*(n-den)


def incidences():
    old = [incidence_score(archived("Link177", name)) for name in ("Link177", "LinkSlack177")]
    assert old == [1488, 1501] and max(old) < 384*DEN
    print(f"Incidence 177, previous scores {old}, targets {384*DEN} and {386*DEN}.")
    for name, data, deg, adj, totals, client, link, score in [
        ("Incidence177", ([8496, 8486], [24, 6], (0, 8, 0, 16, 8), (1300, 1300),
                          (8, 0, 76, 32, 80, 0)), [20, 40, 20], [8, 4, 20],
         (80, 80, 0, 20, 240, 96), 164, 260, 1536),
        ("IncidenceSlack177", ([8504, 8492], [10, 62], (0, 3, 0, 0, 0), (1307, 1307),
                               (3, 0, 77, 32, 80, 0)), [22, 38, 21], [9, 2, 21],
         (81, 80, 0, 21, 241, 98), 166, 264, 1564),
        ("IncidenceSix177", ([8480, 8494], [62, 144], (12, 3, 0, 9, 6), (1306, 1312),
                             (3, 5, 76, 32, 80, 0)), [24, 32, 24], [8, 4, 20],
         (80, 80, 0, 20, 240, 96), 168, 268, 1584),
    ]:
        rows = archived("Incidence177", name)
        assert verify(rows) == data
        assert intrinsic_counts(rows) == (deg, adj, totals)
        assert totals[4] >= 60*DEN and totals[5] >= 23*DEN
        assert client_counts(rows) == (client, 41*DEN) and client >= 41*DEN
        assert link_score(rows) == link >= 65*DEN
        assert incidence_score(rows) == score >= 384*DEN
        assert (score < 386*DEN) == (name == "Incidence177")
        if name == "IncidenceSix177":
            assert [n for n, role, _, _ in rows if role == "last"] == [DEN]
            assert all(x % DEN == 0 for x in deg+adj)
            assert all(n % DEN == 0 for n, _, _, u in rows if u[1])
        print(f"{name}, score {score}, degrees {deg}, contacts {adj}, "
              f"side sums {data[0]}, comparisons {data[1]}.")


def excess_score(rows, den=DEN):
    _, _, (n, energy, *_) = intrinsic_counts(rows, den)
    return energy+2*(n-den)


def excess_profiles():
    old = [excess_score(archived("Incidence177", name))
           for name in ("IncidenceSix177", "IncidenceSlack177")]
    assert old == [232, 234] and max(old) < 60*DEN
    print(f"Excess 177, previous scores {old}, target {60*DEN}.")
    for name, data, deg, adj, totals, client, link, incidence, score in [
        ("Excess177", ([8486, 8498], [86, 104], (4, 0, 0, 2, 2), (1296, 1298),
         (0, 2, 76, 32, 88, 0)), [12, 48, 20], [8, 8, 16],
         (80, 88, 0, 16, 256, 92), 164, 260, 1544, 240),
        ("ExcessSix177", ([8514, 8488], [110, 72], (0, 6, 0, 10, 6), (1302, 1302),
         (6, 0, 76, 32, 88, 0)), [16, 40, 24], [4, 8, 20],
         (80, 88, 0, 20, 256, 96), 172, 272, 1592, 240),
        ("ExcessSlack177", ([8496, 8496], [62, 94], (2, 10, 0, 20, 10), (1291, 1292),
         (10, 0, 76, 32, 96, 0)), [8, 48, 24], [4, 8, 20],
         (80, 96, 0, 20, 272, 96), 172, 272, 1600, 248),
        ("ExcessNext177", ([8488, 8500], [150, 6], (0, 10, 0, 12, 6), (1289, 1289),
         (10, 0, 80, 32, 80, 0)), [28, 32, 24], [4, 8, 20],
         (84, 80, 0, 20, 244, 100), 180, 284, 1648, 240),
        ("ExcessHigh177", ([8488, 8506], [86, 40], (0, 8, 0, 14, 8), (1285, 1285),
         (8, 0, 76, 32, 120, 0)), [4, 32, 44], [0, 8, 24],
         (80, 120, 0, 24, 320, 100), 196, 316, 1864, 272),
    ]:
        rows = archived("Excess177", name)
        assert verify(rows) == data
        assert intrinsic_counts(rows) == (deg, adj, totals)
        assert totals[4] >= 60*DEN and totals[5] >= 23*DEN
        assert client_counts(rows) == (client, 41*DEN) and client >= 41*DEN
        assert link_score(rows) == link >= 65*DEN
        assert incidence_score(rows) == incidence >= 386*DEN
        assert excess_score(rows) == score >= 60*DEN
        assert [n for n, role, _, _ in rows if role == "last"] == [DEN]
        assert all(n % DEN == 0 for n, _, _, u in rows if u[1])
        print(f"{name}, score {score}, degrees {deg}, contacts {adj}, "
              f"side sums {data[0]}, comparisons {data[1]}.")


def component_counts(rows, threshold=14, den=DEN):
    """Return (|U|, F, B bound, slack2, O) and the exact two sides."""
    assert 0 <= threshold <= 19
    slack2 = verify(rows, den)[2][0]
    size = lost = boundary = overflow = 0
    for count, role, (m, b, _, q, e, _, i, j), (loss, on, link, extra) in rows:
        if role in ("pre", "last"):
            overflow += count*max(0, 8+e-threshold)
        elif role == "stay":
            g = i+j-(m-q)-2*(b-loss)
            if q == 8 and not on:
                size += count
                lost += count*(8-g)
            else:
                boundary += count*(g+link-8*on-extra)
    coeff = threshold*(19-threshold)
    rhs = threshold*size + coeff*boundary + (19+coeff)*Fraction(slack2, 2) + 19*overflow
    return (size, lost, boundary, slack2, overflow), 19*lost, rhs


def component_profiles():
    for name, lhs, rhs in [
        ("Excess177", 2869, 2838),
        ("ExcessSix177", 2926, 2184),
        ("ExcessSlack177", 2945, 2749),
        ("ExcessNext177", 2888, 2408),
        ("ExcessHigh177", 2926, 2184),
    ]:
        counts, left, right = component_counts(archived("Excess177", name))
        assert (left, right) == (lhs, rhs) and lhs > rhs
        print(f"Components at M=14, {name} fails with {left} > {right}.")
    for name, expected, deg, adj, report, scores, totals, bounds, margin in [
        ("Component177", ([8504, 8486], [50, 6], (0, 15, 0, 30, 15), (1293, 1293),
         (15, 0, 77, 32, 88, 0)), [13, 48, 20], [6, 10, 16], (81, 88, 0, 16, 257, 93),
         (168, 265, 1560, 242), (153, 152, 14, 0, 0), (2888, 3122), 19),
        ("ComponentSix177", ([8496, 8508], [312, 160], (2, 2, 0, 4, 2), (1298, 1299),
         (2, 0, 76, 32, 88, 0)), [16, 40, 24], [4, 8, 20], (80, 88, 0, 20, 256, 96),
         (172, 272, 1592, 240), (153, 153, 21, 2, 0), (2907, 3701), 19),
        ("ComponentHigh177", ([8498, 8498], [28, 250], (4, 2, 0, 4, 2), (1284, 1286),
         (2, 0, 76, 32, 120, 0)), [4, 32, 44], [0, 8, 24], (80, 120, 0, 24, 320, 100),
         (196, 316, 1864, 272), (154, 154, 14, 4, 0), (2926, 3314), 38),
    ]:
        rows = archived("Component177", name)
        assert verify(rows) == expected
        assert intrinsic_counts(rows) == (deg, adj, report)
        assert report[4] >= 60*DEN and report[5] >= 23*DEN
        assert (client_counts(rows)[0], link_score(rows), incidence_score(rows),
                excess_score(rows)) == scores
        assert all(a >= b*DEN for a, b in zip(scores, (41, 65, 386, 60)))
        if name != "Component177":
            assert all(n % DEN == 0 for n, _, _, u in rows if u[1])
            assert [n for n, role, _, _ in rows if role == "last"] == [DEN]
        remaining = [i+j-(m-q)-2*(b-loss)
                     for n, role, (m, b, _, q, _, _, i, j), (loss, on, _, _) in rows
                     if role == "stay" and q == 8 and not on for _ in range(n)]
        assert sorted(remaining) == [7]*totals[1] + [8]*(totals[0]-totals[1])
        assert component_counts(rows) == (totals, *bounds)
        checks = [component_counts(rows, m) for m in range(20)]
        assert min((b-a, m) for m, (_, a, b) in enumerate(checks)) == (margin, 19)
        print(f"{name}, M=14 totals {totals}, {bounds[0]} ≤ {bounds[1]}, "
              f"minimum surplus {margin} at M=19 over M=0..19, denominator {DEN}.")


def exit_counts(rows, threshold=14, crossings=4, den=DEN):
    """Two initial-link tests and the crossing tests from three through the requested bound."""
    assert 3 <= crossings <= 10 and 0 <= threshold <= 23
    size, lost, boundary, slack2, _ = component_counts(rows, den=den)[0]
    misses = Fraction(slack2, 2)
    over = sum(n*max(0, 8+x[4]-threshold) for n, role, x, _ in rows if role in ("pre", "last"))
    return [(11*lost, 8*size+boundary+12*misses),
            (9*lost, 6*size+boundary+10*misses),
            *((c*lost, threshold*boundary+(threshold+c)*misses+c*over) for c in range(3, crossings+1))]


def exit_profiles():
    for name, expected in [
        ("Component177", ((1368, 932), (456, 196), (608, 196))),
        ("ComponentSix177", ((1377, 949), (459, 311), (612, 312))),
        ("ComponentHigh177", ((1386, 958), (462, 230), (616, 232))),
    ]:
        tests = exit_counts(archived("Component177", name))
        assert tuple(tests[1:]) == expected and all(a > b for a, b in tests)
        print(f"{name}, M=14, initial links and three and four crossings, " +
              ", ".join(f"{a} > {b}" for a, b in tests[1:]) + ".")
    for name, totals, initial, four, minimum in [
        ("Outside177", (155, 113, 7, 0, 0), (1017, 937), (452, 98), (-360, 12)),
        ("EndpointSix177", (153, 103, 21, 0, 0), (927, 939), (412, 294), (-161, 11)),
        ("Exit177", (150, 97, 35, 0, 0), (873, 935), (388, 490), (13, 11)),
        ("ExitSix177", (151, 99, 35, 0, 0), (891, 941), (396, 490), (5, 11)),
    ]:
        rows = archived("Exits177", name)
        assert component_counts(rows)[0] == totals
        assert all(a <= b for _, a, b in (component_counts(rows, t) for t in range(20)))
        degrees, contacts, report = intrinsic_counts(rows)
        if name == "Exit177":
            assert (degrees, contacts, report) == ([13, 48, 20], [0, 16, 16], (81, 88, 0, 16, 257, 93))
        else:
            assert (degrees, contacts, report) == ([16, 40, 24], [4, 8, 20], (80, 88, 0, 20, 256, 96))
            assert all(n % DEN == 0 for n, _, _, u in rows if u[1])
        assert [n for n, role, _, _ in rows if role == "last"] == [DEN]
        scores = (client_counts(rows)[0], link_score(rows), incidence_score(rows), excess_score(rows))
        assert all(a >= b*DEN for a, b in zip(scores, (41, 65, 386, 60)))
        weak, strong, _, crossings = exit_counts(rows)
        assert weak[0] <= weak[1] and (strong, crossings) == (initial, four)
        checks = [exit_counts(rows, t) for t in range(24)]
        assert min((b-a, t) for t, tests in enumerate(checks) for a, b in tests[-1:]) == minimum
        if name.startswith("Exit"):
            assert all(a <= b for tests in checks for a, b in tests)
        print(f"{name}, totals {totals}, 9F test {initial}, 4F test {four} at M=14, "
              f"minimum four-crossing surplus {minimum[0]} at M={minimum[1]} over M=0..23.")


def five_profiles():
    for name, expected in [("Exit177", (485, 405)), ("ExitSix177", (495, 405))]:
        rows = archived("Exits177", name)
        lhs, rhs = exit_counts(rows, 11, 5)[-1]
        assert (lhs, rhs) == expected and lhs > rhs
        print(f"{name}, five crossings at M=11, {lhs} > {rhs}.")
    for name, totals, bounds, minimum, expected, deg, adj, report, scores in [
        ("Five177", (144, 104, 84, 0, 5), (520, 949), 429,
         ([8500, 8484], [20, 132], (0, 4, 0, 8, 4), (1285, 1285), (4, 0, 76, 32, 88, 0)),
         [12, 48, 20], [6, 10, 16], (80, 88, 0, 16, 256, 92), (166, 262, 1544, 240)),
        ("FiveSix177", (149, 103, 49, 0, 5), (515, 564), 49,
         ([8500, 8486], [82, 36], (0, 2, 0, 4, 2), (1283, 1283), (2, 0, 76, 32, 88, 0)),
         [16, 40, 24], [4, 8, 20], (80, 88, 0, 20, 256, 96), (172, 272, 1592, 240)),
    ]:
        rows = archived("Five177", name)
        assert verify(rows) == expected
        assert intrinsic_counts(rows) == (deg, adj, report)
        assert report[4] >= 60*DEN and report[5] >= 23*DEN
        assert (client_counts(rows)[0], link_score(rows), incidence_score(rows),
                excess_score(rows)) == scores
        assert all(a >= b*DEN for a, b in zip(scores, (41, 65, 386, 60)))
        assert [n for n, role, _, _ in rows if role == "last"] == [DEN]
        if name == "FiveSix177":
            assert all(n % DEN == 0 for n, _, _, u in rows if u[1])
        assert component_counts(rows, 11)[0] == totals
        assert all(a <= b for _, a, b in (component_counts(rows, m) for m in range(20)))
        tests = [exit_counts(rows, m, 5) for m in range(24)]
        assert all(a <= b for checks in tests for a, b in checks)
        assert tests[11][-1] == bounds
        assert min((checks[-1][1]-checks[-1][0], m) for m, checks in enumerate(tests)) == (minimum, 11)
        # This varies only the arithmetic coefficient. The graph proof gives five.
        trial = 9 if name == "Five177" else 5
        for k in range(5, trial+2):
            margins = [b-a for m in range(24) for a, b in [exit_counts(rows, m, k)[-1]]]
            assert min(margins) == margins[11]
            assert margins[11] == bounds[1]-bounds[0] - (k-5)*(totals[1]-totals[4])
            assert (min(margins) >= 0) == (k <= trial)
        print(f"{name}, changing only the crossing coefficient, last passing integer {trial}.")
        print(f"{name}, five crossings, M=11 totals {totals}, {bounds[0]} ≤ {bounds[1]}, "
              f"minimum surplus {minimum} at M=11 over M=0..23, denominator {DEN}.")


def nine_counts(rows, threshold=11, auto=False, den=DEN):
    """Count F, B, S, O, P, slack2 and return the two sides in numerator units."""
    assert 5 <= threshold <= 23
    slack2 = verify(rows, den)[2][0]
    lost = boundary = surplus = over = penalty = 0
    for n, role, (m, b, _, q, e, _, i, j), (loss, live, link, extra) in rows:
        if role in ("pre", "last"):
            over += n*max(0, 8+e-threshold)
            penalty += n*max(0, e-11)
        elif role == "stay":
            g = i+j-(m-q)-2*(b-loss)
            include = threshold*(q-8)-5*(q-g) <= threshold*g if auto else q <= 9
            if not live and include:
                lost += n*(q-g)
                surplus += n*(q-8)
            else:
                boundary += n*(g+link-8*live-extra)
    rhs = threshold*(boundary+surplus+penalty) + (threshold+5)*Fraction(slack2, 2) + 5*over
    return (lost, boundary, surplus, over, penalty, slack2), 5*lost, rhs


def check_nine(rows, den):
    """Replay all cumulative cuts, including the sharp incidence option."""
    verify(rows, den)
    degrees, contacts, report = intrinsic_counts(rows, den)
    assert report[4] >= 60*den and report[5] >= 23*den
    scores = (client_counts(rows, den)[0], link_score(rows, den),
              incidence_score(rows, den), excess_score(rows, den))
    assert all(a >= b*den for a, b in zip(scores, (41, 65, 386, 60)))
    assert all(a <= b for _, a, b in (component_counts(rows, m, den) for m in range(20)))
    assert all(a <= b for m in range(24) for a, b in exit_counts(rows, m, 5, den))
    minima = []
    for auto in (False, True):
        values = [nine_counts(rows, m, auto, den) for m in range(5, 24)]
        assert all(a <= b for _, a, b in values)
        minima.append(min((b-a, m) for m, (_, a, b) in enumerate(values, 5)))
    return degrees, contacts, report, scores, minima


def nine_profiles():
    for name, counts, target, bounds in [
        ("Five177", (128, 0, 12, 5, 0, 0), 640, (157, 289, 421)),
        ("FiveSix177", (115, 7, 6, 5, 0, 0), 575, (168, 234, 300)),
    ]:
        totals, lhs, rhs = nine_counts(archived("Five177", name))
        assert (totals, lhs) == (counts, target)
        assert tuple(rhs + 11*k*totals[2] for k in range(3)) == bounds and lhs > max(bounds)
        print(f"{name}, q ≤ 9 at M=11, {lhs} exceeds {bounds} for MS, 2MS and 3MS.")
    for name, den, expected, deg, adj, report, scores, counts, bounds, minimum in [
        ("Nine177", 6, ([12714, 12736], [64, 4], (0, 1, 0, 2, 1), (1914, 1914), (1, 0, 114, 48, 132, 0)),
         [20, 68, 32], [14, 7, 27], (120, 132, 0, 27, 384, 141), (246, 392, 2340, 360),
         (215, 60, 37, 3, 0, 0), (1075, 1082), 7),
        ("NineSix177", 6, ([12724, 12716], [0, 2], (0, 10, 0, 20, 10), (1920, 1920), (10, 0, 114, 48, 132, 0)),
         [24, 60, 36], [6, 12, 30], (120, 132, 0, 30, 384, 144), (258, 408, 2388, 360),
         (266, 72, 50, 4, 0, 0), (1330, 1362), 32),
        ("NineFifths177", 5, ([10598, 10618], [124, 198], (0, 6, 0, 12, 6), (1594, 1594), (6, 0, 95, 40, 110, 0)),
         [20, 50, 30], [5, 10, 25], (100, 110, 0, 25, 320, 120), (215, 340, 1990, 300),
         (163, 60, 13, 3, 0, 0), (815, 818), 3),
    ]:
        rows = archived("Nine177", name)
        assert verify(rows, den) == expected
        assert check_nine(rows, den) == (deg, adj, report, scores, [(minimum, 11)]*2)
        assert [n for n, role, _, _ in rows if role == "last"] == [den]
        if name != "Nine177":
            assert all(n % den == 0 for n, _, _, u in rows if u[1])
        assert all(d[3] <= 9 for _, role, d, u in rows if role == "stay" and not u[1])
        for auto in (False, True):
            assert nine_counts(rows, 11, auto, den) == (counts, *bounds)
        print(f"{name}, denominator {den}, M=11 totals {counts}, {bounds[0]} ≤ {bounds[1]}, "
              f"minimum surplus {minimum} for both selections over M=5..23.")


def stage_counts(rows, den, auto=False):
    """Return |U|, F, B, S, slack2 and the two sides of the live link cut."""
    slack2 = verify(rows, den)[2][0]
    size = lost = boundary = surplus = gain = 0
    for n, role, (m, b, _, q, _, _, i, j), (loss, live, link, extra) in rows:
        if role != "stay":
            continue
        g = i+j-(m-q)-2*(b-loss)
        outside = g+link-8*live-extra
        if not live and (g <= 8 if auto else q <= 9):
            size += n
            lost += n*(q-g)
            surplus += n*(q-8)
        else:
            boundary += n*outside
        gain += n*(outside if live else min(9*g-66, g))
    rhs = 6*size + boundary + 9*surplus + 5*slack2
    if auto:
        assert rhs-9*lost == gain + 5*slack2
    return (size, lost, boundary, surplus, slack2), 9*lost, rhs


def check_stage(rows, den):
    previous = check_nine(rows, den)
    fixed, best = (stage_counts(rows, den, auto) for auto in (False, True))
    assert fixed[2]-fixed[1] >= best[2]-best[1] >= 0
    return previous, fixed, best


def stage_profiles():
    for name, den, counts, lhs, rhs in [
        ("Nine177", 6, (234, 215, 60, 37, 0), 1935, 1797),
        ("NineSix177", 6, (234, 266, 72, 50, 0), 2394, 1926),
        ("NineFifths177", 5, (195, 163, 60, 13, 0), 1467, 1347),
    ]:
        rows = archived("Nine177", name)
        for auto in (False, True):
            assert stage_counts(rows, den, auto) == (counts, lhs, rhs) and lhs > rhs
        print(f"{name}, live link bound for both selections, {lhs} > {rhs}.")
    for name, den, expected, margins, fixed, best in [
        ("Stage177", 12, ([25442, 25486], [42, 90], (0, 22, 0, 44, 22),
                          (3822, 3822), (22, 0, 228, 96, 264, 0)),
         [(199, 11), (87, 11)], ((464, 324, 164, 0, 0), 2916, 2948),
         ((468, 364, 132, 40, 0), 3276, 3300)),
        ("StageWide177", 32, ([67848, 67966], [0, 0], (0, 23, 0, 46, 23),
                              (10189, 10189), (23, 0, 608, 256, 704, 0)),
         [(912, 11), (402, 11)], ((1233, 857, 467, 0, 0), 7713, 7865),
         ((1248, 992, 352, 130, 0), 8928, 9010)),
    ]:
        rows = archived("Stage177", name)
        assert verify(rows, den) == expected
        previous, first, second = check_stage(rows, den)
        assert (first, second) == (fixed, best)
        deg, adj, report, scores, minima = previous
        assert minima == margins
        assert deg == [den*d for d in (4, 10, 6)] and adj == [den*d for d in (1, 2, 5)]
        assert report == tuple(den*d for d in (20, 22, 0, 5, 64, 24))
        assert scores == tuple(den*d for d in (43, 68, 398, 60))
        assert all(n % den == 0 for n, _, _, u in rows if u[1])
        assert [n for n, role, _, _ in rows if role == "last"] == [den]
        assert best[0][0] == sum(n for n, r, _, u in rows if r == "stay" and not u[1])
        supply = []
        for n, role, (m, b, _, q, _, _, i, j), (loss, on, link, extra) in rows:
            if role == "stay" and on:
                allowance = i+j-(m-q)-2*(b-loss)+link-8-extra
                if allowance:
                    supply.append((n, link, extra, allowance))
        assert sorted(supply) == [(den, 1, 0, 3), (4*den, 1, 2, 2)]
        assert best[0][2] == 11*den
        print(f"{name}, denominator {den}, q ≤ 9 totals {fixed[0]}, {fixed[1]} ≤ {fixed[2]}, "
              f"g ≤ 8 totals {best[0]}, {best[1]} ≤ {best[2]}.")


def split_counts(rows, den):
    """Both branches on one set of q = 8 rows, in numerator units."""
    (size, lost, boundary, slack2, over), _, _ = component_counts(rows, 11, den)
    deleted = [(n, d[4]) for n, role, d, _ in rows if role in ("pre", "last")]
    penalty = sum(n*max(0, e-11) for n, e in deleted)
    delta = Fraction(slack2, 2)
    return ((size, lost, boundary, slack2, over, penalty),
            (lost, 22*den + over + delta), (boundary + penalty + delta, 15*den))


def check_split(rows, den):
    check_stage(rows, den)
    totals, few, many = split_counts(rows, den)
    assert few[0] <= few[1] and many[0] >= many[1]
    _, lost, boundary, slack2, _, penalty = totals
    delta = Fraction(slack2, 2)
    deleted = [(n, d[4]) for n, role, d, _ in rows if role in ("pre", "last")]
    for layers in (2, 3):
        assert 5*layers*den <= boundary + delta + penalty
        caps = [layers*t*den + delta + sum(n*max(0, 8+e-t) for n, e in deleted)
                for t in range(24)]
        assert lost <= min(caps)
        # For t >= 24 even the zero-overflow lower bound suffices.
        assert lost <= 24*layers*den + delta
    return totals, few, many


def split_profiles():
    for name, den, expected in [
        ("Stage177", 12, ((464, 324, 164, 0, 3, 0), (324, 267), (164, 180))),
        ("StageWide177", 32, ((1233, 857, 467, 0, 12, 0), (857, 716), (467, 480))),
    ]:
        totals, few, many = split_counts(archived("Stage177", name), den)
        assert (totals, few, many) == expected and few[0] > few[1] and many[0] < many[1]
        print(f"{name}, q = 8, few {few[0]} > {few[1]}, many {many[0]} < {many[1]}.")

    for name, den, sides, expected, counts, delayed in [
        ("Split177", 20, ([42406, 42474], [278, 208], (4, 4, 0, 8, 4), (6370, 6372), (4, 0, 380, 160, 440, 0)),
         ((689, 445, 817, 4, 3, 0), (445, 445), (819, 300)), ([80, 200, 120], [20, 40, 100]),
         (645, 180, 109, 4, 3, 0)),
        ("SplitWide177", 32, ([67846, 67956], [6, 16], (0, 2, 0, 4, 2), (10189, 10189), (2, 0, 608, 256, 704, 0)),
         ((1095, 701, 1359, 0, 3, 0), (701, 707), (1359, 480)), ([128, 320, 192], [32, 64, 160]),
         (1036, 288, 182, 0, 3, 0)),
        ("SplitFive177", 24, ([50872, 50952], [678, 124], (0, 17, 0, 34, 17), (7637, 7637), (17, 0, 456, 192, 528, 0)),
         ((818, 526, 1034, 0, 3, 0), (526, 531), (1034, 360)), ([72, 288, 120], [48, 48, 96]),
         (797, 208, 153, 0, 3, 0)),
    ]:
        rows = archived("Split177", name)
        assert verify(rows, den) == sides and intrinsic_counts(rows, den)[:2] == counts
        assert [n for n, role, _, _ in rows if role == "last"] == [den]
        assert all(n % den == 0 for n, _, _, u in rows if u[1]) == (name != "SplitFive177")
        totals, few, many = check_split(rows, den)
        assert (totals, few, many) == expected
        print(f"{name}, denominator {den}, q = 8, few {few[0]} ≤ {few[1]}, many "
              f"{many[0]} ≥ {many[1]}, counts 2 and 3 each pass all thresholds.")

        # Separate test on g <= 8. Bound twice the delayed mass from
        # both sides for each possible count. No rounding of that mass.
        (_, f, b, s, z), _, _ = stage_counts(rows, den, True)
        o, p = totals[-2:]
        assert (f, b, s, z, o, p) == delayed
        maximum = int((2*(b+s+p)+z)//(10*den))
        for layers in range(maximum+1):
            low = max(0, 2*(f-11*layers*den-o)-z)
            high = min(2*s, 2*(b+s+p-5*layers*den)+z)
            assert low > high
        print(f"{name}, g ≤ 8, no integral count with a shared delayed mass, maximum count {maximum}.")


def intrinsic():
    old = intrinsic_counts(archived())[2]
    assert old == (80, 64, 0, 10, 208, 86)
    assert old[4] < 60*DEN and old[5] < 23*DEN
    rows = archived("Intrinsic177", "Sharp177")
    result = verify(rows)
    assert result == ([8494, 8488], [110, 446], (0, 9, 0, 10, 5), (1291, 1291),
                      (9, 0, 76, 32, 80, 0))
    degrees, contacts, new = intrinsic_counts(rows)
    assert (degrees, contacts) == ([20, 40, 20], [16, 0, 16])
    assert new == (80, 80, 0, 16, 240, 92)
    assert new[4] == 60*DEN and new[5] == 23*DEN
    print(f"Intrinsic 177, denominator {DEN}, density {old[4]} to {new[4]} of {60*DEN}, "
          f"contacts cut {old[5]} to {new[5]} of {23*DEN}.")
    print(f"New profile, degrees 8/9/10 {degrees}, final contacts {contacts}, "
          f"side sums {result[0]}, comparisons {result[1]}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    pinned()
    result = verify(archived())
    assert result == ([8510, 8484], [0, 4], (4, 6, 0, 14, 7), (1304, 1306),
                      (6, 2, 76, 32, 64, 0))
    print(f"Live 177, denominator {DEN}, degrees {result[0]}, comparisons {result[1]}, "
          f"seven totals {tuple(map(int, result[2]))}, loss/gap/live/links/excess/final {result[4]}.")
    intrinsic()
    clients()
    links()
    incidences()
    excess_profiles()
    component_profiles()
    exit_profiles()
    five_profiles()
    nine_profiles()
    stage_profiles()
    split_profiles()
