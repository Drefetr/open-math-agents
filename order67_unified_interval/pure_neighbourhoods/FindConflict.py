"""Optional discovery only. Replay the saved output with Conflict.py."""
import json
import numpy as np
from scipy.optimize import linprog
from Conflict import profiles, column, rhs, SCALE, HERE


def search(B):
    labels = list(profiles())
    rows = [column(v,B) for v in labels]
    obj = [max(0,v[0]-9) for v in labels]
    for j in range(4):
        aux = [0]*36
        aux[23],aux[26+3*j] = -2,1
        rows.append(aux)
        obj.append(0)
    # Search for a separating inequality, including infeasible primal cases.
    A = np.array(rows)
    target = np.array(obj)
    lp = linprog(np.zeros(36),np.vstack((-A,rhs(B))),np.r_[-target,75.99],
                 bounds=[(None,None)]*23+[(None,0)]*13)
    assert lp.success,lp.message
    y = [int(round(v*SCALE)) for v in lp.x]
    for j in range(4):
        y[26+3*j] = max(y[26+3*j],2*y[23])
    y[0] += max(0,max(target*SCALE - A@np.array(y)))
    return [int(v) for v in y]


if __name__=='__main__':
    (HERE/'ConflictPrices.json').write_text(json.dumps(
        [search(B) for B in range(11)],separators=(',',':'))+'\n')
