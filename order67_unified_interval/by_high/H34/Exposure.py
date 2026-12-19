"""Recheck the updated H36 proof. For the retired prices see b737eea."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'H36'))
from Domains import orders, placements
from Prices import check_final, check_regular


def current():
    # The revised H36 data have different dimensions. Rebuild their
    # matrices before checking the absence of the retired rows.
    rows = [(t, v) for t, v in placements()
            if any(t[0][0]-n >= t[0][-1]-1 for n in orders(*t[0][:2]))]
    assert len(rows) == 17252
    main = check_regular(rows)
    last = check_final(rows)
    assert len(main) + len(last) == 67
    failed = {(x, k) for x in (95, 97, 98, 99) for k in (8, 9)}
    for k, lo, hi, *_, cap in last:
        if cap < 0:
            failed.difference_update((x, k) for x in range(lo, hi+1))
    assert not failed
    print('H36 has no repair row. All eight formerly exposed cases are covered.')
    print('For the historical H36 and H37 diagnostics use revision b737eea.')


if __name__ == '__main__':
    current()
