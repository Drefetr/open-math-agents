"""Local controls only. No seed or sender existence is inferred from a sample."""
from itertools import product
from example_host import host


def losses():
    count = 0
    for r, s, m, tq, t in product(range(1,7), range(9), range(5,17), range(15), range(3,9)):
        if m < 2*r or t < r:
            continue
        H = m+r*(40+2*tq+s)
        b = H+32+tq+t
        assert 64+2*tq+t+s+2*r <= b-5
        assert H > 2*r
        count += 1
    print('Mixed neutral bounds tested', count)
    # At a sole neutral shore each represented outside point costs its
    # private group, or more. Test losses sufficient for the three ranks.
    count = 0
    for r, f, loss, used, waste in product(range(1,7), range(6), range(5), range(16), range(5)):
        short = f + loss + (r-1)*used + waste
        assert min(2, f) + min(2, loss) <= short
        if short == 2 and f >= 2:
            assert loss == 0 and f == 2
        count += 1
    print('Sole neutral loss cases tested', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    losses()
    for f in (3,5):
        host(f, twins=3, test_r=2)
