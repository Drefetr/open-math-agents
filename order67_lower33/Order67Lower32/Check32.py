"""Order 67. Exclude H=31 for both remaining excesses by one price vector.

Use python3 -B Check32.py for integer replay. Only --fit requires SciPy.
"""
from pathlib import Path
from itertools import product
import json
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Keep assertions enabled")
HERE = Path(__file__).resolve().parent
PREVIOUS = HERE / 'Order67Excess16'
sys.path.insert(0, str(PREVIOUS))
import Check16 as prior

THETA = prior.THETA
Q = (0, 0, 0, 0, 2, 2, 3, 5)
BASE = {24:5, 25:2, 26:0, 27:0}
TRIPLES = (0, 1, 4, 17, 613, 27826, 9386528)
DENSE = {(11,6):10790, (11,7):1, (12,7):835, (12,8):1}


def finite():
    with tempfile.TemporaryDirectory() as folder:
        for source in (PREVIOUS / 'ExteriorSmall.cpp', HERE / 'Triple.cpp'):
            exe = Path(folder) / source.stem
            subprocess.run(['g++', '-std=c++17', '-O3', str(source), '-o', str(exe)], check=True)
            output = subprocess.check_output([str(exe)], text=True)
            print(output, end='', flush=True)
            if source.stem == 'Triple':
                lines = [s.split() for s in output.splitlines()]
                assert len(lines) == 10
                assert [(int(p[2]),int(p[7]),int(p[-1])) for p in lines[:6]] == [
                    (i, TRIPLES[i], Q[i]) for i in range(1,7)]
                assert {(int(p[2]),int(p[5])):int(p[7]) for p in lines[6:]} == DENSE


def penalty(b,j):
    """Smallest total penalty at full insertion budget j+Q[j]."""
    u,r = divmod(j+Q[j],3)
    return (3-r)*THETA[b+u] + (r*THETA[b+u+1] if r else 0)


def arithmetic():
    prior.deficiency()
    delta = [v-u for u,v in zip(THETA, THETA[1:])]
    assert delta == sorted(delta) and min(delta) == 0 and max(delta) == 14
    assert all(Q[s]<=Q[j] for j in range(7) for s in range(j+1))
    assert max(3*((s+1)//2)-s for s in range(8)) == Q[7]
    assert all(2*((m+1)//2) <= m+int(m==5) for m in (5,6))
    assert 29*36+66*564-70 == 29*1336-546
    assert 31 <= 3*14
    assert all(0<=Q[j]<=2*j for j in range(8))
    # Check the local substitution even when all later spokes are absent.
    # s counts earlier neighbours. t records one spoke count per selection.
    for b in range(6,14):
        for j in range(14-b):
            q = Q[j]
            phi = penalty(b,j)
            for s in range(j+1):
                for t in product(range(s+1), repeat=3):
                    p = sum(t)-s
                    if p>q:
                        continue
                    actual = sum(THETA[b+i] for i in t)
                    assert actual >= phi-14*(q-p+j-s)
                    assert 116*p-actual <= 116*q-phi+14*(j-s)


def system(joint):
    M = prior.V.system(31,14,16,24,31)
    assert M.target == 87*1336
    M.rhs['previousScore'] = M.target
    old,M.cols = M.cols,[]
    cuts = set()
    for v,score,c in old:
        c['previousScore'] = score
        if v[0] == 'vertex':
            _,d,b,t,k,active,r,a = v
            j = d-b-a
            assert j>=0
            score = 87*(d+b)
            if joint and active and b==5:
                score -= 5-t  # A uniform weakening of 42 times the average.
            if not active:
                score -= 29*j       # Sum of exterior j equals 2M.
            if b>=6:
                assert not active and j<=7
                score += 116*Q[j]-penalty(b,j)
            else:
                assert THETA[b]==0
        elif v[0] == 'mark':
            _,u,vv = v
            assert score==0
            score = 14*int(min(u[0],vv[0])>=6)
        elif v[0] == 'cut':
            _,T,e,D,loss = v
            if T>=2*e or D>20 or (e==16 and (D>19 or not joint)):
                continue
            assert e in (14,16) and loss==546 and score==3*546
            cuts.add((e,T,D))
            score += 116*BASE.get(T,0) + 174*int(D>=e+5)
        else:
            assert score==0
        M.add(v,score,c)
    expected = {(14,t,d) for t in range(24,28) for d in range(14,21)}
    if joint:
        expected.update((16,t,d) for t in range(24,32) for d in range(16,20))
    assert cuts == expected
    M.keys.append('previousScore')
    # The D surcharge is a step. Disable the optional affine hull shortcut.
    M.start = len(M.cols)
    return M


def run(fit=False):
    finite()
    arithmetic()
    certify(False,fit)
    certify(True,fit)
    print("All twelve cases excluded.")


def certify(joint,fit):
    M = system(joint)
    assert len(M.cols) == (39247 if joint else 39215)
    path = HERE / ('Prices32.json' if joint else 'Prices14.json')
    p = M.fit() if fit else json.loads(path.read_text())
    print('Joint H=31 e=14,16' if joint else 'H=31 e=14',end=' ',flush=True)
    assert M.verify(p)<0
    if fit:
        path.write_text(json.dumps(p,indent=1,sort_keys=True)+'\n')


if __name__=='__main__':
    run('--fit' in sys.argv)
