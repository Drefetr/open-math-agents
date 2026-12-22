"""The last two large-debt cuts at active order 25, e=16."""
import json
import tempfile
import subprocess
from pathlib import Path
from Incidence25 import model as original
from Order24 import T,V,HERE,compute,costs,Triple


def last(D=0):
    M = original()
    old,M.cols = M.cols,[]
    F,g = costs()
    groups = set()
    if D:
        U = {24:1354,25:1350}[D]
        M.rhs['U'] = -U
        M.rhs['lb1'] = 81*684
        M.rhs['weak'] = 760 if D==24 else 684
        M.rhs['bonus'] = M.rhs['weak']
    else:
        M.rhs['wt'] = M.target
        M.target = 136000
    if D==24:
        M.rhs['legacy'] = M.target
    for v,z,c in old:
        if v[0]=='cut':
            if v[1:3]!=(25,16) or D and v[3]!=D:
                continue
        if not D:
            c['wt'],z = z,0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a,s = v
            h = d-b
            p = b,t,f,int(h==0)
            if f and r+a==13:
                continue
            i = int(b<6 and not f)
            l = b-t-r
            gap = 4*(66-d)-V.B.contacts(13,67,d,b)
            R = r+int(r>0)
            c['ia2'] = 2*R*(l+s)+2*a*s+i*(4*r+2*a+gap*int(d<13))
            need = max(0,2*(25-r-a)-gap*int(d<13)//2)+a
            for q in (3,4,5):
                c['pure',q] = t*max(0,R-q*(1-f))-int(b==13)*2*(25-r)
                c['mix',q] = (h-a-s)*(R+a)+t*max(0,R-q*(1-f))-int(b>=6 and h>0)*need
            if D:
                c['weak'] = -F[d+b]
                c['slackH'] = 2*(13-d)*(t+h-a-s)*int(h>0)
                if b>=6:
                    groups.add(p)
                    floor = 4*T[66-d]
                    if not (r+a):
                        floor = min(floor,18+4*T[65-d])
                    c['root',p] = U+min(2*(h*h//4),h*k)-floor
                m = int(f and b==5)
                c['U'] = -(d+b)
                c['bip'] = m*(U-1002)+(2*r+a)*(13-d)*int(h>0)
                c['lb1'] = 81*c['bonus']-m*(76*81//21)
            else:
                z = 100*(d+b)
        if v[0] in ('mark','bare'):
            if D and v[0]=='mark' and min(v[1][0],v[2][0])>=6:
                c['lb1'] = 81*126
            for p,y in (v[1:],v[1:][::-1]):
                w = y[0]+(y[0] if y[3] else 13)
                if D and p[0]>=6:
                    c['root',p] -= 2*w
                if D and p[0]==5 and p[2]:
                    c['bip'] -= w*(1+int(v[0]=='bare'))
                    if v[0]=='bare':
                        c['lb1'] -= 3*(F[w-2]-F[w]-76)
                if v[0]=='bare' and p[0]>=6 and not y[2] and (not p[3] or p[0]==13):
                    for q in (3,4,5):
                        c['mix' if not p[3] else 'pure',q] += min(q,y[0]-y[1]+int(y[0]>y[1]))
        if D==24:
            c['legacy'],z = z,0
            if v[0]=='vertex':
                j = h-a
                z = 87*(d+b)-29*j*(1-f)
                if b>=6:
                    z += 116*Triple.U.Q[j]-Triple.U.phi(b,j)
            if v[0]=='mark':
                z = 14*int(min(v[1][0],v[2][0])>=6)
            if v[0]=='cut':
                z = 3*v[4]+174
        M.add(v,z,c)
    if D:
        V.B.LIMIT['mix'] = 67*13*13
        for p in sorted(groups):
            M.add(('mix',p),0,{('root',p):1,'slackH':-1})
    M.keys = list(set(M.rhs).union(*(set(c) for _,_,c in M.cols)))
    return M


def replay():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'cross'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'CrossEight.cpp'),'-o',str(exe)],check=True)
        subprocess.run([str(exe)],check=True)
    for name,D in [('LastWidth',0),('Last25',25),('Last24',24)]:
        result = compute(last(D),json.loads((HERE/(name+'.json')).read_text()))
        if not D:
            for t,bound in [(24,1356),(25,1352)]:
                upper = result[25,16,t]+100*(1360-bound)*V.B.SCALE
                print(name,t,upper,flush=True)
                assert upper<0
        else:
            print(name,result[25,16,D],flush=True)
            assert result[25,16,D]<0


if __name__=='__main__':
    replay()
