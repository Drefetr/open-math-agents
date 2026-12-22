"""Additional finite implications for Seven.md. Run next to Six.py."""

from Six import bonus, force


def verify():
    if not __debug__:
        raise RuntimeError('run without -O')
    eligible = 0
    open_counts = [0] * 44
    for f in range(44):
        for c in range(44 - f):
            for b in range(44 - f - c):
                # Fix the members of B and use the least possible number of tens.
                m = b + c + f
                extra = b + 2 * c + 3 * f
                n = max(18, 67 - extra, m)
                if n > 43 or extra < 29:
                    continue
                p = (n - m, b, c, f)
                assert n + bonus(p) >= max(67, n + 29)
                eligible += 1
                if force(p, 5, 7):
                    continue
                open_counts[f] += 1
                assert m >= 20 if f == 0 else m >= 15
                if f == 0:
                    assert n >= 30
                if f in (1, 2):
                    assert c >= 4 and n + m >= 58
                if f in (3, 4):
                    assert n + 2 * m >= 69
    print('Minimal histograms:', eligible)
    print('Uncertified at Q >= 57 by f:', {i: k for i, k in enumerate(open_counts) if k})


if __name__ == '__main__':
    verify()
