"""Replay rr33-v1 decisions and the extra finite claims. No generator imports."""
import argparse
import io
from contextlib import redirect_stdout
from itertools import permutations
from pathlib import Path

from host import bits, free, pack, require
from verify import CUT, DIRECT, REPEAT, catalogue, check, connected, load, ranks, replay

HERE = Path(__file__).resolve().parent
OLD = ('edge', 'cycle5', 'overlap', 'pair', 'pair2')
NEW = ('eight', 'pack', 'two')


def reject(action, message):
    try:
        with redirect_stdout(io.StringIO()):
            action()
    except ValueError as exc:
        require(str(exc).startswith(message), f'unexpected rejection {exc}')
        print(' rejected', message)
        return
    raise ValueError('accepted corruption')


def test_rows(h, s, deck, edges, rows, fixed, domain=None, limit=None):
    g = h['sides'][s][0]
    P = h['P']
    replay({'rows': rows}, g, P, P, 7, edges, fixed, ranks(h['cap'], edges),
           deck, domain, limit)


def eight(h, s, deck, proofs):
    g, shores, H = h['sides'][s]
    P = h['P']
    E = pack(60+11*i+t for i in range(4) for t in (2, 5))
    require(h['n'] == h['N'] == 920 and h['cap'] == 221 and h['p'] == 1
            and H[1] & P == E and connected(g, P), 'eight host')
    require(h['shores'] == [(2, 3), (4, 5)], 'shore labels')
    require(list(map(len, deck.values())) == ([8, 1880, 219014], [12, 2798, 324356])[s],
            'large ranks')
    pair = pack([144, 145])
    require(g[144] >> 145 & 1 and all(t & pair for t in deck[220]), 'outside pair')
    suffix = ~((1 << 146)-1)
    require(all((t & suffix).bit_count() == 198 for t in deck[220]), 'top classes')

    def column(offset, skip=-1, col=0):
        return pack(146+99*j+11*col+offset for j in range(4) if j != skip)

    def test(edges, rows, fixed, domain=None, limit=None):
        test_rows(h, s, deck, edges, rows, fixed, domain, limit)

    for edges in [DIRECT] + catalogue():
        test(edges, [column(j) for j in range(7)], {})
    whole = column(0) | column(1) | column(2)
    boundary = list(bits(h['F'] ^ P))
    require(any(all(H[a] >> b & 1 for a, b in zip(order[::2], order[1::2]))
                for order in permutations(boundary)), 'perfect matching')
    require(free(H, whole) and all(t & whole for traces in deck.values() for t in traces),
            'whole formula')
    for i in range(4):
        a, z = H[2+(i ^ 1)] & P, H[2+i] & P
        require(not pair & (a | z) and {1 << 144, 1 << 145} <=
                {t & ~(a | z) for t in deck[220]}, 'forced pair')
        start = 60 + 11*i
        gadget = ((1 << 11)-1) << start
        local = tuple((g[v] & gadget) >> start for v in bits(gadget))
        require(local == (166, 529, 337, 432, 1038, 1545, 1668, 73, 1548, 354, 368),
                'gadget')
        options = [v for v in range(0, 2048, 2) if free(local, v)]
        fours = [t for t in range(2048) if t.bit_count() == 4 and free(local, t)]
        require(len(fours) == 11 and z & gadget == 1 << start, 'four sets')
        for e, family in [(2, [337, 354, 432, 1545]), (5, [337, 1038, 1545, 1668])]:
            require(all(t in fours and not t >> e & 1 for t in family)
                    and all(any(not v & t for t in family) for v in options), 'local obstruction')

        # Test actual nears on this sign. Other rows only supply labels.
        link = [side[2][2+i] & P for side in h['sides']]
        base = link[0] & link[1] & ~gadget
        marks = [u & ~v for u, v in (link, link[::-1])]
        dummy = [pack(range(j, j+5)) for j in (104+10*i, 109+10*i)]
        require(not (base | marks[s]) & ~z, 'forbidden labels')
        force = dummy[s] | marks[1-s]
        require(all(g[v] & force == force for v in bits(dummy[1-s])), 'switch')
        planted = {base | marks[b] | dummy[1-b] | (t << start)
                   for t in fours for b in (0, 1)}
        require(len(planted) == 22 and planted <= set(deck[219]), 'planted nears')
        require(all(not t & (a | pair | (E & ~gadget)) and t & suffix == z & suffix
                    for t in planted), 'excluded hits')
        U = column(0) | column(1) | column(2)
        test(CUT, [a, 0, z, U, column(3, i), U, 1 << (149+99*i)], {0: a, 2: z}, P, 1)
        V = column(3, i, i % 2) | pack([start+3, start+6])
        for T in (E & gadget, E):
            test(CUT, [a, 0, z, U, V, U, T], {0: a, 2: z}, E)
        # Here i is the repeated link, reversing the previous roles.
        test(REPEAT, [z, z, a, pack([144, 106+10*i]), 1 << 145,
                      column(0, i) | 1 << (110+10*i), column(1, i) | 1 << (111+10*i)],
             {0: z, 1: z, 2: a})
        print('  link', i+2, 'local V choices', len(options), 'nears', len(planted),
              'required E pair', list(bits(E & gadget)), 'outside/packing minima 2/3')
    if s == 0:
        a, z = shores[0]
        fixed = {0: a, 2: z}
        args = (g, P, P, 7, CUT, fixed, ranks(221, CUT), deck)
        one = proofs['0/0/0/one']
        two = proofs['0/0/0/priceE']
        reject(lambda: replay(two, *args, E, 1), 'T overflow')
        reject(lambda: replay(one, *args, E, 1), 'T outside E')
        reject(lambda: replay({'rows': one['rows'][:-1]+[0]}, *args), 'uncovered trace')
        reject(lambda: replay({'no': [81, min(planted)]}, g, P, P, 7, CUT,
                              {0: shores[1][0], 2: shores[1][1]}, ranks(221, CUT), deck),
               'leaf still has a hit')
        require(replay({'unknown': True}, *args) == '?', 'unknown verdict')
        print(' unknown remains ?')


def packing(h, s, deck, proofs):
    g, shores, H = h['sides'][s]
    require(h['n'] == h['N'] == 160 and h['cap'] == 50 and connected(g, h['P']),
            'pack host')
    pair = pack([157, 158])
    require(g[157] >> 158 & 1 and all(t & pair for t in deck[49]), 'pair')
    for d, (x, z) in enumerate(shores):
        require(not pair & (x | z), 'outside')
        if s or d:
            require({1 << 157, 1 << 158} <= {t & ~(x | z) for t in deck[49]},
                    'singleton projections')
    if s:
        return
    x, z = shores[0]
    L = pack([*range(87, 95), 158])
    M = pack([*range(95, 103), 157])
    hbit = 1 << 11
    require(x.bit_count() == 39 and all(g[v] & M == M for v in bits(L)), 'cross edges')
    for group in (L, M):
        target = x | hbit | group
        require(target in deck[49] and target & z == hbit and target ^ x == hbit | group
                and target ^ hbit in deck[48], 'two tops')
    common = pack([11, *range(35, 41), *range(47, 60), *range(130, 157)])
    require(common & z == hbit and not (common | pair) & x, 'near projections')
    require(common & (L | M) == 0, 'near intersection')
    for v in bits(pair):
        require((common | 1 << v) in deck[48] and not (1 << v) & z, 'near')
    require((common | 1 << 157 | 1 << 6) in deck[49], 'private top')
    third = (z ^ hbit) | pack([7, 35])
    require((third ^ z).bit_count() == 3, 'third row distance')
    test_rows(h, s, deck, REPEAT, [x, x, third, pack([11, 157]), hbit, 1 << 158,
                                   pack([38, 87])], {0: x, 1: x})
    for v in bits(x):
        short = x ^ (1 << v)
        tail = [1 << 158, pack([38, 157]), pack([v, 157]), hbit]
        if v == 6:
            tail = [1 << 158, 1 << 157, 1 << 6, pack([11, 35])]
        else:
            test_rows(h, s, deck, REPEAT, [short, short, z] + tail, {})
        test_rows(h, s, deck, REPEAT, [short, x, z] + tail, {1: x, 2: z})
    print('  two conflict tops, third-row distance 3, single/double trims passed 39/38')


def run(name, prior=None):
    if name in OLD:
        src = prior / '21-search' / 'inputs'
        data = load(src / (('pair' if name == 'pair2' else name)+'.json'))
        if name == 'pair2':
            for a in (160, 162):
                data['terminal'].extend([a, a+1])
                data['edges'].extend([[159, a], [a, a+1]])
                data['n'] += 2
                data['cap'] += 1
    else:
        data = load(HERE / 'inputs' / (name+'.json'))
    cert = load(HERE / 'proofs' / (name+'.json'))
    require(cert['bound'] == (2 if name in ('two', 'eight') else None), 'price suite')
    print(name)
    result = check(data, cert, {'eight': eight, 'pack': packing}.get(name))
    negative = set()
    for s in range(2):
        for d in range(2):
            negative.add(f'{s}/{d}/ind')
            if name == 'cycle5':
                negative.add(f'{s}/{d}/bip')
            for o in range(2):
                key = f'{s}/{d}/{o}/'
                if name == 'cycle5' or name == 'pack' and key == '0/0/0/':
                    negative.add(key+'repeat')
                if name == 'eight' or (name in ('pair', 'pair2', 'two', 'pack')
                                        and key == '0/0/1/'):
                    negative.update([key+'empty', key+'zero'])
                    if name in ('eight', 'two'):
                        negative.add(key+'E1')
    require('?' not in result.values() and negative == {k for k, v in result.items() if v == '-'},
            'incomplete run or unexpected result')
    if name == 'pack':
        partial = {k: v for k, v in cert['tests'].items() if not k.startswith('0/0/0/')}
        reject(lambda: check(data, dict(cert, tests=partial)), 'coverage 0/0/0/empty')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prior', type=Path, help='replay the five old hosts instead')
    parser.add_argument('--only', choices=NEW)
    args = parser.parse_args()
    print('order columns empty zero one E1 E five repeat [price priceE at 2]')
    for name in ([args.only] if args.only else OLD if args.prior else NEW):
        run(name, args.prior)
