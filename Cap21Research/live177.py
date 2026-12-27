"""Solver-free replay of terminal-live labels at the order-177 obstruction cell."""
import re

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


def archived():
    path = ROOT / "lean/Live177.lean"
    hosts = list(read(path, "Live177Hosts"))
    block = path.read_text().split("def Live177Entries : Entries := [\n")[1].split("]")[0]
    tags, labels = [], []
    for line in block.split(",\n"):
        pattern = r"  \(⟨(\d+),(\d+),(\d+),(\d+)⟩,⟨(\d+),(\d+),(\d+),(\d+)⟩\)"
        data = tuple(map(int, re.fullmatch(pattern, line).groups()))
        tags.append(data[:4])
        labels.append(data[4:])
    rows = attach(hosts, tags)
    return [(*row, labels[i] if i < len(tags) else (0, 0, 0, 0)) for i, row in enumerate(rows)]


def verify(rows):
    sides, scores, seven, payment = check([row[:3] for row in rows], DEN)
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
    assert live >= 19*DEN and links == 8*DEN+final and extra+final >= 16*DEN
    return sides, scores, seven, payment, (used, gap, live, links, extra, final)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    pinned()
    result = verify(archived())
    assert result == ([8510, 8484], [0, 4], (4, 6, 0, 14, 7), (1304, 1306),
                      (6, 2, 76, 32, 64, 0))
    print(f"Live 177, denominator {DEN}, degrees {result[0]}, comparisons {result[1]}, "
          f"seven totals {tuple(map(int, result[2]))}, loss/gap/live/links/excess/final {result[4]}.")
