"""Incidence inequalities for the one common host. See README.md."""
from collections import defaultdict
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'integration'))
from model import floor
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'active_contacts'))
from deletion_rows import F12,phi

def table(m,r,U,B,H=34):
    Y=H-m
    n=67-H+m
    a=67-H-r
    g=phi(1)
    eq=set('A I M Y balance'.split())
    rows=[]
    def add(v,d):
        rows.append((v,{k:w for k,w in d.items() if w}))
    pairs={}
    for b in range(6,14):
      for p in range(b+1):
        t=b-p
        z={10:17,11:8,12:3,13:0}.get(b,n)
        F=min({10:51,11:37,12:25+int(m>0),13:13}.get(b,2*n),n-p+z,2*(n-p))
        if b>=10 and p-m>17-b or t>=Y:continue
        if 8*p+24*t+6*min(m,p)<floor(b,0):continue
        c=dict(Y=1,balance=-p,x=max(0,b-9),upper=-2*b,width=2*b)
        c['phi']=-a*g[2*b]
        c['rank']=c['angle']=2*p*(b-1)
        c['cap']=2*p*(p-1)+4*(n-p)
        c['min',b,p]=-2*(n-p)+F
        c['pin',b,p]=-2*(n-p)+2*z+(14-b)*t
        c['toC',b,p]=-2*(n-p)+2*z
        if b>=10:c['raw',b,p]=-{10:61,11:73,12:82,13:99+(0,0,1,3,3)[max(0,min(p-m,4))]}[b]
        c['clip',b,p]=4*(n-p)
        c['clip2',b,p]=2*F
        c['clip3',b,p]=2*(2*z+(14-b)*t)
        c['sh',b,p]=U-4*F12[66-b-41]
        relief=4*(F12[66-b-41]-F12[65-b-41])-16
        if p<=r+m:c['sh',b,p]+=relief
        if b==12:
            c['full',b,p]=1
            eq.add(('full',b,p))
            for z0 in range(4):
                for k in range(t+1):
                    costs=(k+z0)*(k+z0-1)//2
                    delta=k-t+2*z0-6
                    add(('full',b,p,z0,k),{('full',b,p):-1,('cnf',b,p):B-costs,('pin',b,p):delta,('clip3',b,p):2*delta,('lose',b,p):-2*k if z0==3 else 0,
                        **{('zero',i):-z0 if z0==3 and k>=i else 0 for i in range(4,11)},

                        ('z3',b,p):24-5*k if z0==3 else 0,
                        **{('zeroH',i):-(2*k-3) if z0==3 and k>=i else 0 for i in range(5,11)}})
        c['s',b,p]=p
        eq.add(('s',b,p))
        c['link',b,p]=t
        eq.add(('link',b,p))
        add(('Y',b,p),c)
        pairs[b,p]=c
    C=[]
    for kind,count in [('A',a),('I',r),('M',m)]:
        if not count:continue
        for h in range(8 if kind=='A' else 5,14):
          for b in range(max(0,6-h,6 if kind=='M' else 0),min(13-h,13 if kind=='M' else 5)+1):
            for R in range(b+1):
                w=2*b+h
                t=b-R
                L=floor(b,h,8 if kind=='A' else 0)
                f=dict(balance=t,upper=-w,width=w,B=-R)
                f[kind]=1
                for i in range(4,11):
                    if t<=9-i:
                        f['zero',i]=Y-t
                        f['zeroH',i]=max(0,h-6)*(Y-t)

                if kind=='A':
                    f.update(e=h-8,D=5-b,u=13-b-h,ext=h-8)
                    f['strict']=-(0,0,513,513,1400,2596)[h-8]
                else:f['ext']=h
                if kind=='I':f.update(S=h)
                if kind=='M':f.update(T=h)
                f['phi']=-(a-int(kind=='A'))*g[w]
                if kind=='A':
                    f['phi']-=8*(g[w-1]-g[w])
                    f['phi']-=R*76
                f['rank']=2*R*(b-1)+(w-4)*h-L
                f['angle']=f['rank']+(-(h%2) if kind=='A' else max(0,10-h))
                f['cap']=2*R*(R-1)+2*h*R+h*(h-4)-L
                f['a',kind,b,h,R]=t
                eq.add(('a',kind,b,h,R))
                C.append((kind,b,h,R))
                add((kind,b,h,R),f)
    for b,p in pairs:
        add(('cost',b,p),{('clip',b,p):1,('clip2',b,p):1,('clip3',b,p):1,('lose',b,p):1,'rank':-1,'angle':-1})
        for kind,u,h,R in C:
            if not p or u==R:continue
            f={('s',b,p):-1,('a',kind,u,h,R):-1,('min',b,p):R,('pin',b,p):2*R,('raw',b,p):u-1,('toC',b,p):R+min(14-b,R),('clip',b,p):-2*(R+h),('clip2',b,p):-2*h,('clip3',b,p):2*(R-h)}
            if b==12:
                f['cnf',b,p]=(h-1)**2//4+1-R
                f['z3',b,p]=h-3
            f['sh',b,p]=-2*(2*u+h)
            if kind=='A':
                f['phi']=g[2*b]-g[2*b-2]
                if p<=r+m:f['sh',b,p]-=(4*(F12[66-b-41]-F12[65-b-41])-16)//p
            add(('C',b,p,kind,u,h,R),f)
        for u,q in pairs:
            if (u,q)<(b,p) or not b-p or not u-q:continue
            f=defaultdict(int)
            for (g1,v),(j,k) in [((b,p),(u,q)),((u,q),(b,p))]:
                f['link',g1,v]-=1
                f['min',g1,v]+=k
                f['pin',g1,v]+=k
                f['raw',g1,v]+=j-1
                f['toC',g1,v]+=k+min(14-g1,k)
                f['clip',g1,v]-=2*k
                f['sh',g1,v]-=4*j
            add(('edge',b,p,u,q),f)
    return rows,eq
