"""Mutations of published certificates and small regression cases."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from instance import load, pairs, parse, require
from suite import examples
from verify import check, domains, reconstruct, works

HERE = Path(__file__).resolve().parent


def reject(name, data, proof, reason):
    try:
        check(data, proof)
    except ValueError as e:
        require(str(e) == reason, f'unexpected error {e}')
        print('rejected', name, '->', reason)
    else:
        raise ValueError('accepted ' + name)


def mutations():
    data = load(HERE/'Mixed.json')
    good = load(HERE/'MixedProof.json')
    extra = load(HERE/'SuiteProof.json')
    cases = dict(examples())
    require(check(data, good, True)['unknown'] == 0, 'incomplete original')
    print('accepted complete Mixed census')
    reject('pretend live', data, dict(good, mode='genuine'), 'header')
    reject('missing sign', data, dict(good, sides=good['sides'][:1]), 'side coverage')
    bad = deepcopy(good)
    bad['sides'][0]['free/EI'].pop()
    reject('missing mixed branch', data, bad, 'edit coverage')
    bad = deepcopy(good)
    bad['sides'][0]['pair'][0]['edit'] = [[1, 6]]
    reject('old change in unedited pair', data, bad, 'wrong edit branch')
    win = next(w for w in good['sides'][0]['free/EI'] if type(w) is dict)
    bad = deepcopy(good)
    bad['sides'][0]['free/I'] = win
    reject('two changes priced as one', data, bad, 'edit price or class')
    bad = deepcopy(good)
    bad['sides'][0]['free/I'] = dict(win, edit=[win['edit'][1]])
    reject('insertion before erasure', data, bad, 'old triangle')
    forged = deepcopy(data)
    forged['keep_three'][0]['edit'].pop()
    reject('wrong price-three upper bound', forged, good, 'price-three witness cost')
    no_upper = check({'host': data['host'], 'keep': data['keep']}, good)
    require(no_upper['sides'][1]['free']['price'] == '>2'
            and no_upper['sides'][0]['keep']['price'] == '>2', 'missing upper bound')
    print('without three-edit witnesses both results only >2')
    bad = deepcopy(good)
    bad['sides'][0]['free/0'][0][1][0] ^= 1
    reject('altered near table', data, bad, 'near table')
    bad = deepcopy(good)
    bad['sides'][0]['free/0'][0][0].pop()
    reject('omitted row', data, bad, 'row coverage')
    bad = deepcopy(good)
    bad['sides'][0]['free/0'][0] = -7
    reject('false triangle', data, bad, 'false triangle')
    bad = deepcopy(good)
    bad['sides'][0]['free/0'][0] = 31
    reject('false cap violation', data, bad, 'false overflow')
    bad = deepcopy(good)
    bad['sides'][0]['keep/0'][0] = 'fixed'
    reject('false pair prune', data, bad, 'fixed pair actually works')
    bad = deepcopy(extra['42'])
    table = bad['sides'][0]['keep/0'][0]
    require(len(table[2]) == 15 and all(x[3] == 48 for x in table[2]), 'lower case')
    print('accepted 15 negative leaves witnessed by nonextendible lower {4,5}')
    table[2][0][3] = 3
    reject('false negative leaf', cases['42'], bad, 'false lower')
    table[2] = []
    reject('missing repeated-row lower', cases['42'], bad, 'missing lower')
    bad['sides'][0]['free/0'][0] = table
    reject('refutation despite a solution', cases['42'], bad, 'surviving extension')
    bad = deepcopy(extra['42'])
    bad['sides'][0]['free/0'][0]['L'] = 7
    reject('new triangle', cases['42'], bad, 'bad extension')


def regressions():
    cases = dict(examples())
    deck = load(HERE/'SuiteProof.json')
    G = pairs(cases['iso33']['side']['edges'], 7)
    for e in ((0, 6), (3, 6)):
        reconstruct(7, 4, G | {e})
    j = domains(7, G)['II'].index(((0, 6), (3, 6)))
    require(deck['iso33']['sides'][0]['free/II'][j] == -73, 'joint triangle 036')
    print('two legal single insertions 06 and 36 jointly create triangle 036')
    G.remove((0, 3))
    old = reconstruct(7, 4, G)
    new = reconstruct(7, 4, G - {(0, 4)})
    require(25 in new[1][2] - old[1][2] and works(old, [66, 96], 0)
            and not works(new, [66, 96], 0), 'fresh near')
    print('erasing 04 exposes near 034 against the fixed nonedge rows 16 and 56')
    data = load(HERE/'Mixed.json')
    edges = pairs(parse(data)[1][0][0]['edges'], 10)
    wins = [x for x in load(HERE/'MixedProof.json')['sides'][0]['free/EI'] if type(x) is dict]
    require(len(wins) == 4, 'mixed count')
    for w in wins:
        erasure, insertion = map(tuple, w['edit'])
        require(len(set(erasure) & set(insertion)) == 1, 'shared endpoint')
        try:
            reconstruct(10, 4, edges | {insertion})
        except ValueError as e:
            require(str(e) == 'old triangle', 'wrong reason')
        else:
            raise ValueError('legal before erasure')
    print('all four Mixed wins share an endpoint and require erasing first')


def cutoff():
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'partial.json'
        data = HERE/'Mixed.json'
        with path.open('w') as out:
            subprocess.run([sys.executable, '-B', HERE/'search.py', data, '--limit', '0'],
                           stdout=out, check=True)
        r = check(load(data), load(path))
        require(r['unknown'] == 20 and r['budgets'] == '???', 'cutoff propagation')
        call = subprocess.run([sys.executable, '-B', HERE/'verify.py', data, path],
                              capture_output=True, text=True)
        require(call.returncode == 2 and 'UNKNOWN' in call.stderr, 'cutoff exit')
        print('limit 0 -> UNKNOWN', r['unknown'], 'tests, exit', call.returncode)


if __name__ == '__main__':
    mutations()
    regressions()
    cutoff()
