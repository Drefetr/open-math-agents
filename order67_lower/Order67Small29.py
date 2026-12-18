"""Integer price checks on the remaining small internal excess at 29 highs."""
import Order67Lower as B
import json,sys
from functools import lru_cache
if not __debug__: raise SystemExit('Keep assertions enabled')
T=B.propagate({(10,37):101,(10,38):110,(10,39):119,(11,47):168,(12,51):178,(12,58):261})
H=29
L=38
@lru_cache(None)
def table(mode):
    return B.losses(mode)

def system(lo,hi,bot=21,top=38,case='plain',width=1352,minimum=15,mode=3):
    M=B.System(H,'slice',lo,hi)
    W=M.cols[:M.start]
    M.cols=[]
    if case=='sum':
        M.rhs.update({'sum':width*minimum,'W':-width,'P':minimum})
    for v,s,c in W:
        if v[0]=='vertex':
            _,d,b,t,k,f=v
            w=d+b
            h=d-b
            low=b<6
            l=b-t
            p=(b,t,f,int(d==b))
            pure=d==b>=10
            if d==b==12: c['priv',p,3,2]=12*(H-1-t)-492
            assert s % 13 == 0
            score=29*(s//13)-3*([0]*10+[6,16,30,44])[b]
            if f: c['dense']=10*(h>=9)-2
            if case=='sum':
                c['W']=-w
                c['sum']=(minimum-2*t)*w
                if pure:c['P']=1
            M.eq.update([('r',p),('s',p)])
            cap=4*(66-d)-B.floors(d,b,t)[1]
            if d==13: assert cap==26
            for r in range(l+1):
                for a in range(8*f,h+1):
                    C=c.copy()
                    C['r',p]=-r
                    C['s',p]=-a
                    X=a*(h-a)
                    C['ai']=2*(l-r)*(r+a)+X+f*(4*(l-r+h-a)+cap)
                    C['ia']=2*r*(l-r+h-a)+X+int(low and not f)*(4*(r+a)+cap)
                    C['ai2']=2*(l-r+int(l>r))*(r+a)+2*X+f*(4*(l-r+h-a)+(cap if d<13 else 0))
                    C['ia2']=2*(r+int(r>0))*(l-r+h-a)+2*X+int(low and not f)*(4*(r+a)+(cap if d<13 else 0))
                    if case=='sum' and pure:
                        assert hi<=14
                        C['sum']+=width-4*T[12][66-b]+32*(r==0)
                    M.add(v+(r,a),score,C)
            continue
        if v[0] in ('bare','mark'):
            _,x,y=v
            for p,q in ((x,y),(y,x)):
                if q[2]:c['s' if v[0]=='mark' else 'r',p]+=1
                if v[0]=='bare':
                    if p[0]==12 and p[3]:
                        z=q[0]-q[1]
                        c['priv',p,3,2]+=6*z-2*max(0,2-z)
                    if case=='sum' and p[0]>=6 and not (p[3] and p[0]>=10):
                        c['sum']+=2*((q[0] if q[3] else 13)+q[0])
            if v[0]=='mark' and all(p[0]<6 and not p[2] for p in (x,y)): c['tur']=-3
        M.add(v,s,c)
    M.start=len(M.cols)
    for t,e,d,l in table(mode):
        if bot<=t<=top and lo<=e<=hi:
            C={'live':-t,'e':-e,'debt':-d,'one':1,'dense':e,'tur':(L-t)**2}
            for tag in ['ai','ia','ai2','ia2']: C[tag]=-4*t*(L-t)
            M.add(('cut',t,e,d,l),3*l,C)
    M.target=87*1336
    if case in ('max','min','debt'):
        W=M.cols
        M.cols=[]
        M.rhs['weighted']=M.target
        M.target=1000*(width+2 if case=='max' else 15 if case=='debt' else 1-minimum)
        for v,s,c in W:
            c['weighted']=s
            z=0
            if v[0]=='vertex':
                z=v[1]+v[2] if case=='max' else -int(v[1]==v[2]>=10)
            if case=='debt':z=(5-v[2])*v[5] if v[0]=='vertex' else 0
            M.add(v,1000*z,c)
    keys=set(M.rhs)
    for _,_,c in M.cols: keys.update(c)
    assert M.eq<=keys
    M.keys=sorted(keys,key=lambda x:(x not in M.eq,str(x)))
    return M

def run(name,args,fit=False):
    M=system(*args)
    path=B.HERE/'prices'/('29_small_'+name+'.json')
    print(path.name,end=' ',flush=True)
    prices=M.fit() if fit else json.loads(path.read_text())
    bound=M.verify(prices,strict=not fit)
    if fit and bound<0: path.write_text(json.dumps(prices,indent=1,sort_keys=True)+'\n')
    return bound

cases={'E':(16,22,32,38,'plain',1352,15,4),'debt':(8,14,21,38,'debt'),'max':(8,14,21,38,'max'),'min':(8,14,21,38,'min'),'A':(8,14,21,24,'sum'),
       'B':(8,14,25,28,'sum'),'C':(8,14,29,38,'sum'),'D':(16,22,21,31),'F':(24,30)}
if __name__=='__main__':
    fit='--fit' in sys.argv
    results=[run(name,cases[name],fit) for name in ([k for k in sys.argv[1:] if k!='--fit'] or cases)]
    assert max(results)<0
