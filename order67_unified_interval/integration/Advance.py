"""Strengthen the frozen 99c13359 input without changing its replay."""
from Matrix import *
from deletion import terminal
from deletion_rows import DROP
from stability import Ledger, SCALE
from weighted_cost import charge
from contacts import CAP
from verify import load_data
import json

def excess(a):
    return max(16,2*(a//4+1))

def orders(a,E):
    return [a-s for s in range(a-24) if E>=excess(a-s)+DROP[s]]

def hit(a,E):
    return a-min(orders(a,E))+1

def greedy(a,E,D,j):
    w,q=terminal(j,True)
    for i in range(j):
        n=a if not i else 25+j-1-i
        e=E if not i else 16+8*(j-1-i)
        k=max(8,18-(2*D+10*i-e)//n)
        w+=2*k
        q+=51*k+56
    return w,q

def incidence():
    with open(PARENT/'simultaneous_selection'/'transition'/'Incidence25.csv') as f:
        rows={(int(v['a']),int(v['e']),int(v['D'])) for v in csv.DictReader(f) if v['outcome']=='excluded'}
    assert len(rows)==45
    return rows

def transfer(source,tree,out):
    excluded=incidence()
    with open(PARENT/'inactive_recurrence'/'closure43'/'population.csv') as f:
        possible={(int(z['E']),int(z['e']),int(z['D'])) for z in csv.DictReader(f) if z['H']=='42'}
    with open(tree) as f:
        tab={tuple(map(int,(z['H'],z['a'],z['E'],z['D']))):
             list(map(int,(z['loss'],z['X'],z['pure'],z['eleven'])))
             for z in csv.DictReader(f) if z['m']=='25' and int(z['D'])<=89}
    count=0
    with open(out,'w') as f:
        for line in open(source):
            if line.startswith('0 '):
                f.write(line)
                continue
            row=list(map(int,line.split()))
            H,a,E,D,e,j=row[:6]
            if a<25 or E<excess(a) or (H==33 and a==25 and e>18):continue
            s=hit(a,E)
            if j>s or 16+8*(j-1)>E:continue
            L,x,P,B=tab[H,a,E,D]
            w,q=greedy(a,E,D,j)
            if H==33 and (a,e,D) in excluded: x=4*H+1
            if H==33 and (e>22 or (e>=20 and D-e>=8)): x=4*H+1
            if H==42 and (E,e,D) not in possible: x=4*H+1
            row[6]=max(row[6],w)
            row[7]=max(row[7],q,29*1336-L)
            for i,t in ((8,x),(10,P),(12,B)):row[i]=max(row[i],t)
            assert 1<=s<=row[23]
            row[23]=s
            print(*row,file=f)
            count+=1
    print('After order, excess and deletion tests',count)

def specialise(table,out):
    inputs=load_data(Path(table).read_bytes())
    prices=json.loads((PARENT/'active_contacts'/'Stability.json').read_text())
    assert SCALE==10**18
    total=0
    with open(out,'w') as f:
        for a in range(25,35):
            book=Ledger(inputs,a)
            rows=set()
            groups=defaultdict(list)
            for i,tag in enumerate(book.tags):
                if tag[0]!='v':continue
                _,d,b,k,p,q,target=tag
                kind='A' if k else 'I' if b<6 else 'M' if b<d else 'P'
                groups[kind,b if kind=='P' else 0,p if kind=='P' else 0].append(i)
            for source,ys in prices[str(a)].items():
                for y in ys:
                    b,allowance,r=book.price(int(source),y)
                    limit=min([a]+[int(k[3:]) for k in y if k.startswith(('all','out'))])
                    coeff=[y.get(k,0) for k in ('high','stateD','width','boundary','few')]
                    h,d,w,c,m=coeff
                    assert min(w,c,m)>=0
                    vtop=allowance[0]//67
                    gaps={key:vtop-max(r[i] for i in ix) for key,ix in groups.items()}
                    deletion=[(int(k[3:]),v) for k,v in y.items() if k.startswith(('all','out'))]
                    for E,states in book.state.items():
                        if not excess(a)<=E<=52 or hit(a,E)>limit:continue
                        constants={b-sum(allowance)-r[i]-d*D+w*book.tags[i][3]
                                   for D,i in states.items()}
                        assert len(constants)==1
                        # Keep actual E in the pure-root charge. Every other
                        # column still costs at most its old allowance.
                        gamma=min((gap+sum(v*(charge(a,j,b,p,E)-charge(a,j,b,p))
                                           for j,v in deletion))//p
                                  for (kind,b,p),gap in gaps.items() if kind=='P' and b>=10 and p)
                        assert gamma>=0
                        row=(a,E,constants.pop(),*coeff,gamma,*(gaps[k,0,0] for k in 'AIM'))
                        assert max(map(abs,row))<10**30
                        rows.add(row)
            print(a,len(rows),'fixed excess lines',flush=True)
            total+=len(rows)
            for row in sorted(rows):print(*row,file=f)
    print(total,'transferred integer prices')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    if len(sys.argv)==3:specialise(*sys.argv[1:])
    else:transfer(*sys.argv[1:])
