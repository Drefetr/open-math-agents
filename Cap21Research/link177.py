"""Independent eight-position link census. Lean proves the exclusion directly."""
from pathlib import Path
import re


def census():
    # Position 0 is the other eight, 1..4 are tens, 5..7 are nines.
    # The four edges from 0 to the tens are fixed. The tens are independent.
    free = [(u, v) for v in range(5, 8) for u in range(v)]
    assert len(free) == 18
    possible = firm = survive = 0
    for mask in range(1 << len(free)):
        adj = [30, 1, 1, 1, 1, 0, 0, 0]
        for bit, (u, v) in enumerate(free):
            if mask >> bit & 1:
                if adj[u] & adj[v]:
                    break
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        else:
            if min(a.bit_count() for a in adj) < 2:
                continue
            possible += 1
            # Fix the colour at 0. Count monochromatic edges twice.
            if any(sum((a & (paint if paint >> i & 1 else ~paint)).bit_count()
                       for i, a in enumerate(adj)) <= 2 for paint in range(0, 256, 2)):
                continue
            firm += 1
            # Intersect all nonempty stable sets. Survives requires an
            # empty intersection so that every position can be omitted.
            common = 255
            for subset in range(2, 256, 2):
                if all((a & ~subset).bit_count() <= int(i <= 4)
                       for i, a in enumerate(adj) if subset >> i & 1):
                    common &= subset
            survive += common == 0
    return possible, firm, survive


def independent_masks():
    path = Path(__file__).resolve().parents[1] / "order67_lean/lowerdensity/SmallData.lean"
    links = [list(map(int, row.split(", "))) for row in
             re.findall(r"def link[0-6] : Case := ⟨\[([0-9, ]+)\]", path.read_text())]
    tested = survive = 0
    for adj in links:
        assert len(adj) == 8
        for tens in range(256):
            if tens.bit_count() < 4 or any(a & tens for i, a in enumerate(adj) if tens >> i & 1):
                continue
            tested += 1
            # Even a nine is allowed at every unmarked position.
            common = 255
            for subset in range(1, 256):
                if all((a & ~subset).bit_count() <= (tens >> i & 1)
                       for i, a in enumerate(adj) if subset >> i & 1):
                    common &= subset
            survive += common == 0
    return len(links), tested, survive


if __name__ == "__main__":
    counts = census()
    if counts != (3622, 126, 0):
        raise ValueError(counts)
    print(f"Link census, 262144 choices, {counts[0]} triangle-free of minimum degree two or more, "
          f"{counts[1]} firm, {counts[2]} surviving.")
    masks = independent_masks()
    if masks != (7, 10, 0):
        raise ValueError(masks)
    print(f"Incidence census, {masks[0]} links, {masks[1]} independent masks, {masks[2]} surviving.")
