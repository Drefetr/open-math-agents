"""Cross-check the literal data and recursion in the uncompiled Lean draft."""
from ast import literal_eval
from pathlib import Path
import re
from search import BARE, DECK, LINK, p, v, adjacency, mask, selected


def replay():
    text = Path(__file__).with_name('Obstruction.lean').read_text()
    words = re.findall(r'\[[0-9,\n ]+\]',text.split('def rows ')[1].split('def edgeAt')[0])
    red,blue,tail = map(literal_eval,words)
    cases = text.split('def tests :')[1].split('set_option')[0]
    for col,head,chunk in [(6,red,cases.split('| true =>')[1].split('| false')[0]),
                           (9,blue,cases.split('| false =>')[1])]:
        rows = head+tail
        assert rows == adjacency((BARE|selected(col,LINK))-{(p,v)})[:v]
        tests = literal_eval(chunk.strip())
        assert tuple(map(mask,tests)) == DECK[col]
        assert all(len(set(t))==len(t)==7 for t in tests)
        calls = 0
        def reject(ts,chosen):
            nonlocal calls
            calls += 1
            if not ts:
                return False
            t = ts[0]
            if any(x in chosen for x in t):
                return reject(ts[1:],chosen)
            return all(x==p or any(rows[x]>>y&1 for y in chosen) or
                       reject(ts[1:],[x]+chosen) for x in t)
        assert reject(tests,[])
        print('Literal mask and transversal replay, sign and calls',col,calls)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    replay()
