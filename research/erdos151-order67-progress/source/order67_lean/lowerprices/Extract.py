"""Reconstruct and audit typed rates from the historical source. No optimiser."""
from collections import Counter
from pathlib import Path
import json, sys

if not __debug__:
    raise SystemExit('Enable assertions')
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SRC = ROOT / 'order67_lower'
sys.path[:0] = [str(SRC), str(ROOT)]
import Order67Lower as B

names = ('vertex','bare','mark','unit','slack','repair','receive','cut')

def record(*xs):
    return '⟨' + ','.join(map(str,xs)) + '⟩'

def array(xs):
    return '[' + ','.join(xs) + ']'

def key(p):
    b,t,a,l = p
    return record(b,t,str(bool(a)).lower(),str(bool(l)).lower())

def code(p):
    b,t,a,l = p
    return ((14*b+t)*2+a)*2+l

def tree(rows):
    if len(rows)==1:
        return rows[0][1]
    mid = len(rows)//2
    return '(if j < %d then %s\n else %s)'%(rows[mid][0],tree(rows[:mid]),tree(rows[mid:]))

def emit(H, label, path):
    tag = f'{H}_{label}'
    kind = label != 'excess'
    M = B.System(H,**dict(B.cases(H))[label])
    prices = json.loads((SRC/'prices'/(tag+'.json')).read_text())
    upper = M.verify(prices)
    if tag=="26_excess":
        assert prices["flow"]==891167 and prices["L"]<0 and "flow" not in M.eq
        try:
            M.verify({**prices, "flow": -prices["flow"]},strict=False)
        except AssertionError:
            pass
        else:
            raise AssertionError("negative flow rate accepted")
    keys = sorted({p for p,*_ in B.domain(True)})
    assert len(keys)==162
    used=set()
    def get(k):
        used.add(str(k))
        return prices.get(str(k),0)
    def rates(p):
        tails = array(f'({i},{get(("tail",p,i))})' for i in range(1,12) if get(('tail',p,i)))
        priv = array(record(a,b,z,get(('priv',p,a,b))) for a,b,z in B.private(*p[:2])
                     if p[3] and get(('priv',p,a,b)))
        return record(get(('bare',p,0)),get(('bare',p,1)),
                      *(get((i,p)) for i in ('mark','raw','clip','back','unit','inside','need')),
                      tails,priv)
    root = tree([(code(p),rates(p)) for p in keys])
    defects = Counter()
    for v,s,c in M.cols:
        z = s*B.SCALE+sum(prices.get(str(i),0)*n for i,n in c.items())
        defects[v[0]]=max(defects[v[0]],z)
    correction = sum(B.LIMIT[i]*defects[i] for i in names)
    book = record(H,str(kind).lower(),str(kind and label in ('e8','e16','e24')).lower(),
                  *(get(i) for i in ('H','L','live','e','debt','one','exchange','flow')),
                  record(*(defects[i] for i in names)),'rates')
    assert set(prices)<=used
    assert f'{tag}.json {len(M.cols)} columns {len(prices)} prices gap {upper-correction} rounding {correction} upper {upper}\n' in (SRC/'verification/complete.log').read_text()
    ns = 'Erdos151.Order67.LowerPrices.P'+tag
    lines = ['import order67_lean.lowerprices.Columns',f'namespace {ns}',
             'set_option maxRecDepth 10000','set_option maxHeartbeats 4000000',
             'def rates (p : Key) : Rates :=\n let j := p.code\n '+root,
             'def book : Book := '+book,
             f'theorem result : book.upper = {upper} := by decide +kernel']
    header = ['set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']
    def save(name, part):
        (path.parent/(path.stem+name+'.lean')).write_text('\n'.join(part+[f'end {ns}','']))
    save('Rates',lines)
    blocks, imports = [],[]
    # Smaller batches for the two last books on a memory-constrained builder.
    split = {'29_excess':84, '27_e8':0}.get(tag,168)
    starts = list(range(0,min(split,len(keys)),12))+list(range(split,len(keys),4))
    for i in starts:
        head = [f'import order67_lean.lowerprices.{path.stem}Rates',f'namespace {ns}']+header
        for j in range(i,min(i+(12 if i<split else 4),len(keys)),2):
            b = 's'+str(j)
            head += [f'def {b} : List Key := '+array(map(key,keys[j:j+2])),
                     f'theorem t{j} : {b}.all (test book) = true := by decide +kernel']
            blocks.append(b)
        save('B'+str(i),head)
        imports.append(f'import order67_lean.lowerprices.{path.stem}B{i}')
    save('',imports+['import order67_lean.lowerprices.Pure', f'namespace {ns}']+header+[
        'theorem privOK : PrivOK book := by',
        '  have a : groups.all (fun p => (book.rates p).priv.all (allowed p)) = true := by decide +kernel',
        '  simpa only [PrivOK,List.all_eq_true] using a',
        'theorem columns : Checked book := by','  apply checked',
        '  rw [show groups = '+' ++ '.join(blocks)+' by decide +kernel]',
        '  simp only [List.all_append, Bool.and_true, '+', '.join('t'+b[1:] for b in blocks)+']'])
def losses(path):
    table = {(t,e,d):l for t,e,d,l in B.losses(0)}
    assert len(table)==98224
    triples = {(t,e,d) for t in range(21,42) for e in range(8,103,2)
               if 14*t<=48*e for d in range(e,5*t+1)}
    assert table.keys()==triples
    assert max(7*(l-d)-3*t-9*e for (t,e,d),l in table.items()) == -107
    assert all(0<=v<1024 for v in table.values())
    for (t,e,d),l in table.items():
        if e<=14:
            q,r=divmod(d,t)
            assert l==(12 if q==0 else 10+4*q+2*(6*r>=t))
    ns = 'Erdos151.Order67.LowerPrices.Loss'
    imports=[]
    blocks=[]
    defs=[]
    def dump(name, lines):
        (path/(name+'.lean')).write_text('\n'.join(lines+[f'end {ns}','']))
    for t in range(21,42):
        start=t%3==0
        if start:
            lines=['import order67_lean.lowerprices.Loss',f'namespace {ns}',
                   'set_option maxRecDepth 5000','set_option maxHeartbeats 4000000']
            imports.append(f'import order67_lean.lowerprices.Loss{t}')
        pairs=[]
        for e in range(8,103,2):
            if 14*t>48*e: continue
            data = sum(table[t,e,d]<<(10*(d-e)) for d in range(e,5*t+1))
            assert all((data>>(10*(d-e)))%1024==table[t,e,d] for d in range(e,5*t+1))
            pairs.append((e,hex(data)))
        lines += [f'def row{t} (j : Nat) : Nat := '+tree(pairs),
                  f'theorem ok{t} : line row{t} {t} = true := by decide +kernel']
        defs.append((t,'row'+str(t)))
        if t%3==2:
            dump('Loss'+str(t-2),lines)
    dump('LossTable',imports+[f'namespace {ns}','def lookup (j : Nat) : Nat → Nat := '+tree(defs),
        'theorem checked {t : Nat} (lo : 21 ≤ t) (hi : t ≤ 41) : line (lookup t) t = true := by',
        '  have h : '+' ∨ '.join('t = '+str(t) for t,_ in defs)+' := by omega',
        '  rcases h with '+' | '.join('rfl' for _ in defs)] +
        [f'  · exact ok{t}' for t,_ in defs])

if __name__=='__main__':
    losses(Path(sys.argv[1]))
    emit(26,'excess', Path(sys.argv[1])/'P26_excess.lean')
    emit(26,'e8', Path(sys.argv[1])/'P26_e8.lean')
    for H in (27,28,29):
        emit(H,'excess', Path(sys.argv[1])/f'P{H}_excess.lean')
    emit(27,'e8', Path(sys.argv[1])/'P27_e8.lean')
    emit(26,'e30', Path(sys.argv[1])/'P26_e30.lean')
