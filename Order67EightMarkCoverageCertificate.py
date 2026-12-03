"""Check the provenance of the clauses in the Lean resolution certificate."""

import ast
from pathlib import Path
import re

from Order67FourteenHighMaxTenTenEightSpokes import TerminalSearch, terminal_choices
from Order67TerminalScreen import vertices


PROFILE = ((0, 8, 16, 34, 36, 24), (2, 1, 1, 2, 2, 0), 0, 0, (7, 7, 7, 6, 6, 7))


def read_groups(source, field):
    pattern = rf"^  {field} := #(\[.*?^  \])"
    found = re.search(pattern, source, flags=re.MULTILINE | re.DOTALL)
    if found is None:
        raise ValueError(f"Missing certificate field {field}")
    return tuple(tuple(row) for row in ast.literal_eval(found.group(1)))


def verify():
    source = Path(__file__).with_suffix(".lean").read_text(encoding="utf-8")
    rows = read_groups(source, "rowGroups")
    pairs = read_groups(source, "maskGroups")
    forbidden = read_groups(source, "forbidden")
    choices = terminal_choices(PROFILE, independence=12, coverage=True)
    search = TerminalSearch(choices)
    offset = len(choices.options)

    if len(rows) + len(pairs) + len(forbidden) != 77:
        raise ValueError("Unexpected size of the certificate input")
    row_groups = {tuple(vertices(domain)) for domain in search.domains.values()}
    if any(group not in row_groups for group in rows):
        raise ValueError("A certificate row group is outside the profile")
    mask_groups = {tuple(offset + i for i in vertices(mask)) for mask in choices.required}
    if any(group not in mask_groups for group in pairs):
        raise ValueError("A certificate mask group is outside the profile")

    for left, right in forbidden:
        if not 0 <= left < offset or not left < right < offset + len(choices.masks):
            raise ValueError(f"Out-of-range certificate pair: {left}, {right}")
        if right < offset:
            same_mark = choices.options[left][0] == choices.options[right][0]
            if same_mark or search.compatibility_mask(left) & (1 << right):
                raise ValueError(f"Compatible certificate terminals: {left}, {right}")
        elif choices.allows[left] & (1 << (right - offset)):
            raise ValueError(f"Available certificate mask: {left}, {right}")
    print("Verified all 77 certificate input clauses for the eight-mark profile", flush=True)


if __name__ == "__main__":
    verify()
