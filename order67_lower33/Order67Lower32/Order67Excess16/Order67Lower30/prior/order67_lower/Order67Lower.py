"""Check integral dual prices for order 67. SciPy is only used with --fit.
Run in any directory. The parent repository supplies the original profile functions.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import argparse, hashlib, json, subprocess, sys, tempfile
if not __debug__:
    raise SystemExit('Enable Python assertions')
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from Order67G11Verify import profiles, contacts
from Order67G11TwentyFiveVerify import floors
from Order67LowerFloors import PUBLISHED_12, check, propagate

T12 = dict(PUBLISHED_12)
T12[56] = 235
THETA = [0]*11 + [3,7,14]
SCALE = 10**8
LIMIT = dict(vertex=67, bare=435, mark=435, unit=67*13*12,
             slack=8*67*67, repair=67, receive=67*67*39, cut=1)
SLICES = [(8,14),(16,22),(24,28),(30,48),(50,102)]
def f(i):
    return 2*(i*i+T12[66-i])-67*i

@lru_cache(None)
def compare(d,b,mu):
    return min(f(i)+f(j)-mu*(d+b-i-j) for i in range(b,d+1)
               for j in range(b,d+1) if i+j<=d+b and (d==b or i+j>2*b))

@lru_cache(None)
def losses(mode=0):
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'live')
        flags=[['-DT56'],['-DULTRA','-DWEIGHTED'],['-DULTRA','-DNINE'],['-DULTRA','-DNINE','-DWEIGHTED'],['-DULTRA','-DNINE','-DWEIGHTED','-DSTRICTCUT']][mode]
        if mode>=2:
            from NineLoss import check_nine
            check_nine()
        subprocess.run(['g++','-std=c++17',*flags,'-O3',str(HERE/'LiveDeletion.cpp'),'-o',exe],check=True)
        data = subprocess.check_output([exe])
    assert hashlib.sha256(data).hexdigest()==['232a26728a0d7cbd6d863ecf0a6ffa9fb9ffc2e2745b36567d1d385febf618e6',
        '931ef7a9bc04fc61271afe965b7712105019abfe69e89d9731d0d212d8b3d615',
        '87d976801bda72d950e5d4ebdd408109aee0ae4f0225b4179c9356bb0aae7ea5',
        'dae5239420e4592568df92a664665ec85f696b4ec8b0ba43c61d593ce3570bd2','961e156f802dfb4bc260697f1b29225a2bdec6f8a57a0f1e689d6d0f9e00cda7'][mode]
    rows = [tuple(map(int,x.split(b','))) for x in data.splitlines()[1:]]
    assert len(rows)==194348
    return [r for r in rows if r[1]%2==0]

def domain(live):
    for d,b,k,delta,m,_ in profiles(13,67):
        h = d-b
        if k+3<=h:
            moment = (h*(h-1+3*k)+2*(k+3)-1)//(2*(k+3))
            m = max(m,min(max((3*h+1)//2,3*k,moment),2*h-5+(h-3-k)**2))
        assert h*delta<=2*m<=h*k
        for t in range(b+1):
            if (b+k>=11 and b-t>6) or (b+k>=12 and b-t>5): continue
            if contacts(13,67,d,b)>2*(4*(b-t)+12*t+11*h): continue
            for a in range(1+int(live and h>=8 and h-k>=4)):
                if a and b==5 and t<=2: continue
                yield (b,t,a,int(d==b)),d,k,delta,m

def tail(h,k,delta,m,i):
    lo,hi = h-1-k,h-1-delta
    tot = h*(h-1)-2*m
    if i<=lo: return tot-h*i
    if i>=hi: return 0
    return (tot-lo*h)*(hi-i)//(hi-lo)

@lru_cache(None)
def private(b,t):
    # All entries give den*C >= c + num*D for a pure high root.
    if b<11: return ()
    zmax = [8,3,0][b-11]
    rates = [(1,2)]
    if b==11: rates += [(3,1),(2,1),(1,1)]
    if b==12: rates += [(1,1)]
    def bound(z,D):
        base = 4*(66-b)-2*b*(14-b)+2*D-4*z
        if b==11: return max(base,148 if t<=6 or z>=6 else 146,150 if z>=7 else 0)
        if b==12: return max(base,168 if z==3 else 166)
        return base
    return tuple((p,q,min(p*bound(z,D)-q*D for z in range(zmax+1)
                          for D in range(b*(14-b)+1))) for p,q in rates)

class System:
    def __init__(self,H,kind,lo=0,hi=0,r=None,drop=0,mu=53,**opts):
        self.H,self.kind,self.args = H,kind,opts
        self.eq = {'H','L'}
        self.rhs = {'H':H,'L':67-H}
        self.cols = []
        live = kind!='colour'
        mode=0 if H<=27 else 1 if H==28 else 2
        weighted = kind=='slice' and mode==0 and hi<=28
        self.target = {'colour':2*mu*drop,'excess':103,'slice':(87 if mode==1 else 39)*1336}[kind]
        if r is not None: self.rhs['tri']=-6*r
        B,A,R = set(),set(),set()
        for p,d,k,delta,m in domain(live):
            b,t,a,pure = p
            h,high = d-b,int(b>=6)
            R.add(p)
            raw,clip = floors(d,b,t)
            if b==d==10 and 19+t<=H: clip=124
            if d==13 and b>=9: raw=192
            c = Counter({'H' if high else 'L':1,('raw',p):-raw,('clip',p):4*(H-t-high)-clip})
            if kind=='colour':
                s = -compare(d,b,mu)
                if H==27: s=3*s-2*mu*(h==2)
                if r is not None: c['tri']=h*(h-4)
            elif kind=='excess': s=a*(h-8)
            else:
                s=39*(d+b-(max(h-3,0) if k+1==h else 0))-26*(h==2)
                if weighted: s-=3*THETA[b]
                if mode==1: s=(s//13)*29-3*([0]*10+[6,16,30,44])[b]
                if a: c.update({'live':1,'e':h-8,'debt':5-b})
            if b:
                B.add(p)
                for j,z in enumerate([b-t,t]):
                    self.eq.add(('bare',p,j))
                    c['bare',p,j]=-z
            if h:
                A.add(p)
                self.eq.add(('mark',p))
                c['mark',p]=-h
                c['unit',p]=h*(h-1)-2*m
                for i in range(1,12): c['tail',p,i]=tail(h,k,delta,m,i)
                if a: c['inside',p]=h-8
            if high:
                c['back',p]=-4*(67-H-d+t)
                if pure and b>=11:
                    for den,num,z in private(b,t): c['priv',p,den,num]=den*4*(H-t-1)-z
                    c['anc',p]=t*(13-(b-t)+14-b)+2*[8,3,0][b-11]-2*(66-b-4*(b-t))
            if d==13 and b<6: c['need',p]=-1
            self.add(('vertex',d,b,t,k,a),s,c)
        for x,y in combinations_with_replacement(sorted(B),2):
            c=Counter()
            for p,q in ((x,y),(y,x)):
                b,t,a,pure=p
                u,v,aa,pp=q
                if not (v if b>=6 else u-v): break
                c['bare',p,int(u>=6)]+=1
                c['raw',p]+=2*(u-1)
                c['clip',p]+=2*(u-v-int(b<6))
                if b>=6: c['back',p]+=2*((u if pp else 13)-v)
                if pure and b>=11:
                    if u<6: c['anc',p]-=2*(5-u)
                    for den,num,z in private(b,t):
                        c['priv',p,den,num]+=2*den*(u-v)-num*max(0,14-b-u+v)
            else: self.add(('bare',x,y),0,c)
        for x,y in combinations_with_replacement(sorted(A),2):
            c=Counter()
            for p,q in ((x,y),(y,x)):
                b,t,a,pure=p
                u,v,aa,pp=q
                c['mark',p]+=1
                c['raw',p]+=2*u
                c['clip',p]+=2*(u-v)-4*(u>=6)
                if a and not aa:
                    c['inside',p]-=1
                    if kind=='slice': c['e']-=1
                if b>=6:
                    if u>=6: c['back',p]-=4
                    for i in range(1,12): c['tail',q,i]+=i
            self.add(('mark',x,y),0,c)
        for p,q in product(sorted(A),repeat=2):
            c={('raw',p):1,('clip',p):1,('unit',q):-1}
            if p[0]>=6:
                for i in range(1,12): c['tail',q,i]=-1
            if r is not None: c['tri']=-1
            self.add(('unit',p,q),0,c)
        for p in sorted(R):
            b,t,a,pure=p
            c={('back',p):1,'exchange':-1} if b>=6 else {('clip',p):-1,'exchange':1}
            self.add(('slack',p),0,c)
            if b<6 and not pure:
                for j,pay in enumerate([{('raw',p):-1,('clip',p):-1},{('raw',p):-6},{'flow':-6}]):
                    self.add(('repair',p,j),0,{('need',p):1,**pay})
            if b<=8:
                self.add(('receive',p),0,{('raw',p):-1,('clip',p):-1,'flow':1,('need',p):1})
        self.start=len(self.cols)
        if kind=='slice':
            self.eq.update(('live','e','debt','one'))
            self.rhs['one']=1
            for t,e,d,L in losses(mode):
                if t>67-H or not lo<=e<=hi: continue
                s=39*L+(3*[0,81,113,137][e//8] if weighted else 0)
                if mode==1: s=3*L
                self.add(('cut',t,e,d,L),s,{'live':-t,'e':-e,'debt':-d,'one':1})
        keys=set(self.rhs)
        for _,_,c in self.cols: keys.update(c)
        assert self.eq<=keys
        self.keys=sorted(keys,key=lambda x:(x not in self.eq,str(x)))
    def add(self,v,s,c):
        self.cols.append((v,s,c))
    def verify(self,prices,strict=True):
        assert set(prices)<=set(map(str,self.keys))
        P={k:prices.get(str(k),0) for k in self.keys}
        assert all(type(v)==int and (v>=0 or k in self.eq) for k,v in P.items())
        gap=-self.target*SCALE-sum(P[k]*v for k,v in self.rhs.items())
        errors=Counter()
        for v,s,c in self.cols:
            assert type(s)==int and all(type(x)==int for x in c.values())
            z=s*SCALE+sum(P[k]*val for k,val in c.items())
            errors[v[0]]=max(errors[v[0]],z)
        correction=sum(LIMIT[k]*v for k,v in errors.items())
        print(len(self.cols),'columns',len(prices),'prices','gap',gap,'rounding',correction,'upper',gap+correction,flush=True)
        if strict: assert gap+correction<0
        return gap+correction
    def fit(self):
        import numpy as np

        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix
        J=self.cols
        if self.start<len(J):
            # Just an accelerator. verify() still checks the unabridged table.
            Z=J[self.start:]
            # Retain the upper envelope for each fixed (t,e).
            # Other cut coefficients must be affine in D within that pair.
            hulls={}
            for rec in Z:
                (_,t,e,d,L),s,_=rec
                A=hulls.setdefault((t,e),[])
                while len(A)>1:
                    u,v=A[-2][0][3],A[-1][0][3]
                    if (A[-1][0][4]-A[-2][0][4])*(d-v)>(L-A[-1][0][4])*(v-u): break
                    A.pop()
                A.append(rec)
            J=J[:self.start]+[rec for A in hulls.values() for rec in A]
        idx={k:i for i,k in enumerate(self.keys)}
        I,K,X=zip(*((idx[r],j,x) for j,(_,s,c) in enumerate(J) for r,x in c.items() if x))
        M=coo_matrix((X,(I,K)),shape=(len(idx),len(J))).tocsr()
        w=np.array([self.rhs.get(k,0) for k in self.keys])
        p=len(self.eq)
        res=linprog([-s for v,s,c in J],-M[p:],-w[p:],M[:p],w[:p],method='highs-ipm')
        assert res.success,res.message
        self.witness=[(v,float(x)) for x,(v,s,c) in zip(res.x,J) if x>1e-8]
        return {str(k):round(x*SCALE) for k,x in zip(self.keys,np.r_[res.eqlin.marginals,-res.ineqlin.marginals]) if round(x*SCALE)}

def cases(H):
    if H==28:
        for j,r in enumerate([0,2,5,9,14,20,27,None]):
            yield 'colour'+str(j),dict(kind='colour',r=r,drop=j)
    elif H<=27: yield 'colour',dict(kind='colour',mu=41 if H==27 else 53)
    yield 'excess',dict(kind='excess')
    slices=SLICES if H<=27 else [(8,22),(24,38),(40,54),(56,102)] if H==28 else [(32,38),(40,46),(48,102)]
    for lo,hi in slices: yield f'e{lo}',dict(kind='slice',lo=lo,hi=hi)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fit',action='store_true')
    parser.add_argument('counts',type=int,nargs='*',default=[26,27,28,29])
    args=parser.parse_args()
    check(propagate({}))
    assert propagate({(11,47):168})[12][56]==235
    for H in args.counts:
        assert 26<=H<=29
        for label,kw in cases(H):
            path=HERE/'prices'/f'{H}_{label}.json'
            M=System(H,**kw)
            print(path.name,end=' ',flush=True)
            P=M.fit() if args.fit else json.loads(path.read_text())
            gap=M.verify(P,strict=not args.fit)
            if args.fit and gap<0:
                path.parent.mkdir(exist_ok=True)
                path.write_text(json.dumps(P,sort_keys=True,indent=1)+'\n')
if __name__=='__main__': main()
