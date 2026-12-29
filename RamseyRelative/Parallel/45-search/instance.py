"""Common JSON interface. No edit, row or proof rules live here."""
import json
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def load(path):
    def unique(items):
        obj = dict(items)
        require(len(obj) == len(items), 'duplicate key')
        return obj
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


def pairs(values, n):
    require(type(values) is list, 'pair list')
    for e in values:
        require(type(e) is list and len(e) == 2 and all(type(x) is int for x in e)
                and 0 <= e[0] < e[1] < n, 'pair labels')
    result = {tuple(e) for e in values}
    require(len(values) == len(result), 'duplicate pair')
    return result


def parse(data):
    require(type(data) is dict and len({'host', 'side'} & data.keys()) == 1
            and set(data) <= {'side', 'host', 'keep', 'three', 'keep_three'}, 'input keys')
    if 'host' in data:
        from host import validate
        info = validate(data['host'])
        sides, mode = info['sides'], info['status']
        require(len(sides) == 2 and mode in ('control', 'genuine'), 'host verdict')
    else:
        sides, mode = [data['side']], 'abstract'
    for s in sides:
        require(type(s) is dict and set(s) == {'n', 'cap', 'edges'}, 'side')
        require(type(s['n']) is int and s['n'] >= 0 and type(s['cap']) is int
                and s['cap'] >= 4, 'order or cap')
        pairs(s['edges'], s['n'])
    keep, three, keep_three = (data.get(k, [None]*len(sides))
                               for k in ('keep', 'three', 'keep_three'))
    for options in (keep, three, keep_three):
        require(type(options) is list and len(options) == len(sides)
                and all(x is None or type(x) is dict for x in options), 'side options')
    require(all(q is None or p is not None for p, q in zip(keep, keep_three)),
            'missing pair for price three')
    return mode, list(zip(sides, keep, three, keep_three))
