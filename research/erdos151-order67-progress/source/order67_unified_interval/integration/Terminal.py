"""Reprice terminal deletion partners on the common population."""
import csv, gzip, hashlib, json, subprocess, sys
from pathlib import Path
from collections import defaultdict
from Advance import hit
from partners import Ledger, coefficients, stronger, two_costs, BASE
from weighted_cost import charge
from verify import deletion_table, SCALE
from Catalogue import check, save, pipe, namedtuple

HERE=Path(__file__).resolve().parent


def vectors():
    p=json.loads((BASE/'Partners.json').read_text())
    for k,y in p['prices'].items():
        H,a,E,t=map(int,k.split(','))
        yield a,E,y
    for book in (p['final'],json.loads((BASE/'Parity.json').read_text())):
        for k,both in book.items():
            H,a,E=map(int,k.split(','))
            for y in both:
                yield a,E,y


def specialize(work):
    data=deletion_table()
    primary=list(vectors())
    assert len(primary)==257 and SCALE==10**18
    total=0
    with (work/'partner.lines').open('w') as stream:
        for a in range(27,35):
            book=Ledger(data,a)
            tags=[(i,*tag[1:-1]) for i,tag in enumerate(book.tags) if tag[0]=='v']
            book.rhs['oneRoot']=8*(2*(67-a)-20)
            for w in range(540,1201,20):
                book.rhs[f'solo{w}']=w
            for i,d,b,k,p,q in tags:
                for label,v in coefficients(a,d,b,k,p,q).items():
                    if v:book.rows[label].append((i,v))
                if (k and d<13) or (not k and d==b and b<9):
                    book.rows['odd'].append((i,1))
                if k:book.rows['gap'].append((i,13-b-k))
                if a in (31,32):
                    book.rows['both'].append((i,coeff_core(a,k,b,d,p,q)))
            if a in (31,32):book.rhs['both']=two_costs(a)
            lines=set()
            for E in range(38,53,2):
                if E not in book.state:continue
                for label in list(book.rows):
                    if label.startswith('tight'):del book.rows[label]
                tight=(28<=a<=32 and E in (44,46))
                if tight:
                    for i,d,b,k,p,q in tags:
                        for label,v in stronger(a,E,d,b,k,p,q).items():
                            if v:book.rows[label].append((i,v))
                for order,source,y in primary:
                    if order!=a:continue
                    # 'tight' depends on E. Regenerate at the target E.
                    solo=any(t.startswith(('solo','oneRoot')) for t in y)
                    refined=any(t.startswith('tight') for t in y)
                    selected='both' in y
                    assert 'few' not in y and not (solo and (refined or selected))
                    if refined and not tight:continue
                    if selected and (E!=52 or a not in (31,32)):continue
                    if any(t.startswith('pair') for t in y) and E>50:continue
                    if any(t.startswith('pair3_') for t in y) and E>44:continue
                    deletions=[(int(t[3:]),z) for t,z in y.items() if t.startswith(('all','out'))]
                    if deletions and min(j for j,z in deletions)<hit(a,E):continue
                    # The source check permits each deletion row. Membership
                    # in the target set of terminal sizes was checked above.
                    base,allow,res=book.price(source,y)
                    assert all(book.rhs.get(k,0)==0 for k in
                               ('gap','odd','pureCase','maxC','boundary','high'))
                    high=y.get('high',0)
                    debt=y.get('stateD',0)+y.get('gap',0)
                    width=y.get('width',0)
                    cut=y.get('boundary',0)-y.get('maxC',0)
                    supp=-y.get('pureCase',0)
                    odd=y.get('odd',0)
                    constants={base-sum(allow)-res[i]-debt*D+width*book.tags[i][3]
                               +y.get('gap',0)*(D-E) for D,i in book.state[E].items()}
                    assert len(constants)==1
                    # Minimise the unpaid residual in each population. On A
                    # charge slack, extra internal incidences and crossings
                    # successively, spending each part of the gap only once.
                    cls=defaultdict(dict)
                    for i,d,b,k,p,q in tags:
                        kind='A' if k else 'I' if b<6 else 'M' if d>b else max(9,b)
                        key=(13-d,q-k,d-b-q) if k else (b,p)
                        gap=allow[0]//67-res[i]
                        cls[kind][key]=min(gap,cls[kind].get(key,gap))
                    mins={k:min(g.values()) for k,g in cls.items()}
                    rest={k:g-mins['A'] for k,g in cls['A'].items()}
                    slopes=[]
                    for l in range(3):
                        coef=min(g//v[l] for v,g in rest.items() if v[l])
                        rest={v:g-coef*v[l] for v,g in rest.items()}
                        assert min(rest.values())>=0
                        slopes.append(coef)
                    gamma=min((g-mins[b]+sum(z*(charge(a,j,b,p,E)-charge(a,j,b,p))
                              for j,z in deletions))//p for b in range(10,14)
                              for (_,p),g in cls[b].items() if p)
                    assert gamma>=0
                    branch=3 if selected else 2 if refined else 1 if solo else 0
                    limit=0 if refined or selected or odd else 11 if 'starO' in y else 999
                    coeff=(constants.pop()+a*mins['A'],high,debt,width,cut,supp,odd,
                           mins['I'],mins['M'],*slopes,*(mins[b] for b in range(9,14)),gamma)
                    assert len(coeff)==18 and max(map(abs,coeff))<10**30
                    lines.add((a,E,branch,limit,*coeff))
            print(a,len(lines),'partner inequalities',flush=True)
            for row in sorted(lines):print(*row,file=stream)
            total+=len(lines)
    print(total,'conditional partner inequalities')


def coeff_core(a,k,b,d,p,q):
    from exterior import core
    return core(a,2,int(k>0),b,d-b,p,q)


def search(work):
    code=(HERE/'Fibre.cpp').read_text()
    def patch(before,after):
        nonlocal code
        assert code.count(before)==1
        code=code.replace(before,after)
    patch('bool search(Row', (HERE/'Terminal.inc').read_text()+'\nbool search(Row')
    patch('assert(argc==5 || argc==9);',
          'assert(argc==10); cerr<<loadLines(argv[9])<<" partner lines"<<endl; --argc;')
    patch('int lo=target?target:l.x;', 'if(target && target<77)return false; int lo=target?target:max(l.x,77);'.replace('; int',';\n    int'))
    patch('int aa=ceilpos(5*a-e-u-l.k1,2)',
          'if(H==33 && (a!=34 || e!=18 || E!=18 || D>23 || c))continue;\n        int aa=ceilpos(5*a-e-u-l.k1,2)')
    patch('if(advanced && H==42 && e==28){',r'''
                            if(H==33){
                                assert(!m && !r && u==D-18);
                                int loss=1-((u+parity)%2);
                                int tau=max(loss,x-D-(D>=22?71:73));
                                if(tau>3*(H-P) || x<D+69+tau)continue;
                                rest-=tau-loss;
                                if(2*x<ww+2*(tau-loss) || 44*x+8*P+4*B<qw+58*(tau-loss))continue;
                                if(48*x+4*P<ten+58*(tau-loss) || 52*x<six+58*(tau-loss))continue;
                            }
                            if(advanced && H==42 && e==28){''')
    patch('int charge[44];','Partners partners[44]; int charge[44];')
    patch('charge[m]=ceiling(bound,scale);',
          'charge[m]=max(ceiling(bound,scale),partners[m].prepare(l,c,u,m,parity));')
    patch('if(actual<0)continue;',
          'if(actual<0 || !partners[m].passes(E,H-m,rich,cnt,x))continue;')
    (work/'terminal.cpp').write_text(code)
    subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',work/'terminal.cpp',
                    '-o',work/'terminal'],check=True)
    subprocess.run([work/p for p in ('terminal','newrules','prices','next',
                     'terminal.csv','trueE','origins','repeatRoutes.csv','rates',
                     'partner.lines')],check=True)
    def other(data):
        return [v for v in data.splitlines() if v.split(b',')[1]!=b'33']
    assert other((work/'repeatRoutes.csv').read_bytes())==other(gzip.decompress((HERE/'Routes.csv.gz').read_bytes()))


def catalogue(work,write):
    with gzip.open(HERE/'Residual.csv.gz','rt') as f:
        old={tuple(int(x[k]) for k in 'HaEDej'):x for x in csv.DictReader(f)}
    with (BASE/'paired_bounds.csv').open() as f:
        paid={tuple(int(x[k]) for k in 'HaE'):int(x['X_min']) for x in csv.DictReader(f)}
    with gzip.open(HERE/'Transport.csv.gz','rt') as f:
        origins={tuple(int(x[k]) for k in 'HaEDe')+(1,) for x in csv.DictReader(f)}
    assert len(origins)==360
    with (work/'terminal.csv').open() as f:
        data=csv.reader(f)
        header=next(data)
        V=namedtuple('V',header)
        vs=[V(*map(int,x)) for x in data]
    assert len(vs)==len({v[:6] for v in vs})==40852
    assert origins<={v[:6] for v in vs}
    for v in vs:
        if v.H==33:
            assert (v.a,v.E,v.e,v.j,v.X)==(34,18,18,1,69+v.D)
            assert v.D in range(18,24) and check(v)[5]==1362
        b=old[v[:6]]
        assert v.X>=max(77,int(b['X']),paid.get(v[:3],0))
        assert v.Xmax<=int(b['Xmax']) and (v.near&~int(b['near']))==0
    # The Omit proof follows the integer width test. The driver rechecks
    # every D at each width before removing the six reduced records.
    assert len([v for v in vs if v.H==33])==6
    with (HERE/'OmitAudit.csv').open() as f:
        cuts={(int(z['W']),int(z['D'])) for z in csv.DictReader(f) if int(z['upper'])<0}
    assert all((W,v.D) in cuts for W in (1362,1366,1370) for v in vs if v.H==33)
    vs=[v for v in vs if v.H>33]
    assert origins<={v[:6] for v in vs}
    save(work,'Latest.csv',' '.join(header)+' r T c i K W Q loss',
         (tuple(v)+check(v) for v in vs))
    raw=(work/'Latest.csv').read_bytes()
    dest=HERE/'Latest.csv.gz'
    if write:dest.write_bytes(gzip.compress(raw,mtime=0))
    assert gzip.decompress(dest.read_bytes())==raw

    def summary(rows,x=None):
        lo=x if rows and x else min((v.X for v in rows),default=None)
        hi=x if rows and x else max((v.Xmax for v in rows),default=None)
        return (len({z[:4] for z in rows}),len({z[:3] for z in rows}),len(rows),
                len({z[:4] for z in rows if z[:6] in origins}),lo,hi,
                min((z.E for z in rows),default=None),max((z.E for z in rows),default=None),
                max((z.D for z in rows),default=None),max((z.e for z in rows),default=None),
                pipe(z.j for z in rows),lo-1 if lo else None)
    groups=defaultdict(list)
    rows={'all':vs}
    for v in vs:groups[v[:3]].append(v)
    for h in range(33,44):rows[f'H{h}']=[v for v in vs if v.H==h]
    for E in (20,22,24):rows[f'H43_E{E}']=[v for v in vs if v.H==43 and v.E==E]
    for x in range(67,81):rows[f'X{x}']=[v for v in vs if v.near>>(x-67)&1]
    for a in (24,25,26):rows[f'a{a}']=[v for v in vs if v.a==a]
    for r in (0,1,2):rows[f'r{r}']=[v for v in vs if v.a+v.H==67-r]
    rows['single_guaranteed']=[v for v in vs if v.hit==1]
    rows['single_outer']=[v for v in vs if v.j==1]
    rows['original33_route']=[v for v in vs if v[:6] in origins]
    assert {(v.H,v.a,v.E) for v in rows['X77']}=={
        (h,67-h,E) for h,values in [(34,[44,46,48]),(35,[44,46,48,52]),
        (36,[44,46,48,52]),(37,[44,52]),(38,[44,46])] for E in values}
    for x,limit in [(77,7),(78,9)]:
        for v in rows['X'+str(x)]:
            assert v.a+v.H==67 and 34<=v.H<=38 and v.E in (44,46,48,52)
            assert v.j>=2 and v.D-v.e<=limit
    fields='states groups records from33 Xmin Xmax Emin Emax Dmax emax j sufficient_cap'
    save(work,'Endpoint.csv','stratum '+fields,
         ((k,*summary(g,int(k[1:]) if k.startswith('X') else None)) for k,g in rows.items()))
    save(work,'Breakdown.csv','H a E '+fields,
         ((*k,*summary(g)) for k,g in sorted(groups.items())))
    for name in ['Endpoint.csv','Breakdown.csv']:
        content=(work/name).read_bytes()
        if write:(HERE/name).write_bytes(content)
        assert content==(HERE/name).read_bytes()
    print((work/'Endpoint.csv').read_text(),end='')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    work=Path(sys.argv[1]).resolve()
    if '--cached' not in sys.argv:
        specialize(work)
    assert hashlib.sha256((work/'partner.lines').read_bytes()).hexdigest()==(
        '744a119abc2b89432b0a9c7f87c8f05f29096886f3fdd6273102651ed680809f')
    search(work)
    catalogue(work,'--write' in sys.argv)
