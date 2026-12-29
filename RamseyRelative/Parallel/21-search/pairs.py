"""Print the connected family instance with q additional edges."""
import argparse
import json
from pathlib import Path


def build(q):
    if type(q) is not int or q < 0:
        raise ValueError('nonnegative pair count required')
    d = json.loads(Path(__file__).with_name('inputs').joinpath('pair.json').read_text())
    for i in range(q):
        a = d['n']
        d['terminal'].extend([a, a+1])
        d['edges'].extend([[159, a], [a, a+1]])
        d['n'] += 2
        d['cap'] += 1
    return d


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('q', type=int)
    print(json.dumps(build(p.parse_args().q), separators=(',', ':')))
