"""Order 67. Check graph-independent arithmetic. Python 3.10+, standard library.
Optional argument: path to order67_unified_interval at commit 77b22059c2.
"""
from itertools import combinations_with_replacement, product
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import csv
import sys

# Imported finite private-group inputs of inactive_recurrence/Coverage.md.
caps = {8:[21,27], 9:[18,26,30], 10:[24,30,33,35], 11:[22,26], 12:[], 13:[]}
Z = {8:17, 9:13, 10:8, 11:5, 12:2, 13:0}
# a, U, V, p8..p12, R, t, c
base = [
    (25,30,30,[45,72,67,72,-243],84,633,615),
    (26,30,30,[27,60,55,60,-255],60,645,765),
    (27,12,12,[7,22,27,27,-65],30,269,349),
    (28,180,240,[51,330,455,495,-585],510,4845,7125),
    (29,6,12,[0,12,19,24,3],24,213,345)]
fine = [
    (26,30,30,[69,102,97,102,-213],144,603,555),
    (28,20,20,[35,61,71,71,-69],102,429,525),
    (29,10,10,[10,23,28,28,-42],36,222,330)]


def floors(a,U,V):
    out = {}
    for d in range(8,14):
        choices = []
        for z in range(Z[d]+1):
            i = Z[d]-z
            C = caps[d][i] if i<len(caps[d]) else d*min(5,14-d)
            q = 67-a-z
            choices.append(U*max(q,2*q-C)+V*q)
        out[d] = min(choices)
    return out


def run(row,advanced):
    a,U,V,P,R,t,c = row
    f = floors(a,U,V)
    s = min((U+V)*d-P[d-8] for d in range(8,13))
    for d in range(8,14):
        price = P[d-8] if d<13 else 0
        for w in range(14-d):
            assert (13-d-w)*((U+V)*d-price)+t*(d-8)+s*w <= c+f[d]

    def pay(d, partners):
        return max([F(0)]+[F(f[d+r]-f[d]-(U+V)*sum(13-w for w in partners[:r]),13-d)
                            for r in range(1,min(13-d,len(partners))+1)])

    for k in range(4,14):
        assert 8*k>=a and R+V*(8*k-a)>=k*max(p-V*i for i,p in enumerate(P))
    for k in range(4):
        for p in combinations_with_replacement(range(8,13),k):
            for j in range(k+1):
                h = max(0,sum(p)-a+k-j)
                cost = V*h+F(2*V,5)*max(0,sum(p[:j])-(1 if j==1 else 2)*h)
                if k==2 and j==0:
                    cost = min(2*V,pay(p[0],[p[1]])+pay(p[1],[p[0]]))
                if k==3 and j==0 and advanced:
                    vals = []
                    for mask in range(8):
                        g = mask.bit_count()
                        extra = 0
                        for i,d in enumerate(p):
                            pts = [w for l,w in enumerate(p) if l!=i and not(mask>>(3-l-i)&1)]
                            extra += pay(d,pts)
                        vals.append(extra+min(V*max(h,2*g),U+V*max(h,2+g),2*U+V*max(h,4)))
                    cost = min(vals)
                assert R+cost>=sum(P[d-8] for d in p),(a,k,p,j,cost)
    rhs = a*c+(67-a)*R
    assert min(t,s)>0 and 2*t>10*V
    print(a,'triple' if advanced else 'pair', 's',s,'rhs',rhs,'t',t,'cap',2*(rhs//(2*t)))
    return t,s,rhs,2*t-10*V


def audit_venn(row,advanced):
    # Direct Venn cells for pairs/triples, integer arithmetic at scale 60.
    # All possible marked subsets are tested. No mask of blocked pairs assumed.
    a,U,V,P,R,t,c = row
    f = floors(a,U,V)
    checks = 0
    for k in (2,3):
        for deg in combinations_with_replacement(range(8,13), k):
            target = 60*(sum(P[d-8] for d in deg)-R)
            for J in range(1<<k):
                limit = a-k+J.bit_count()
                # A loss of V per repeated incidence suffices beyond this point.
                stop = max(0,(target+60*V-1)//(60*V))
                for trip in range(1 if k==2 else stop//2+1):
                    for two in product(range(stop), repeat=1 if k==2 else 3):
                        eta = sum(two)+2*trip
                        if eta>=stop or sum(deg)-eta>limit:
                            continue
                        singles = [d-trip-sum(two)+(two[i] if k==3 else 0)
                                   for i,d in enumerate(deg)]
                        if min(singles)<0:
                            continue
                        cost = 60*(eta*V+trip*U)+24*V*sum(n for i,n in enumerate(singles) if J>>i&1)
                        if J==0 and (k==2 or advanced):
                            for i,d in enumerate(deg):
                                choices = [p for l,p in enumerate(deg) if l!=i and
                                           trip+two[0 if k==2 else 3-i-l]<=1]
                                gain = 0
                                for m in range(1,1<<len(choices)):
                                    if d+m.bit_count()<=13:
                                        room = sum(13-p for l,p in enumerate(choices) if m>>l&1)
                                        gain = max(gain,f[d+m.bit_count()]-f[d]-(U+V)*room)
                                cost += gain*(60//(13-d))
                            if k==2 and eta==1 and not advanced:
                                # In the bare-edge exception, drop both payments.
                                assert target<=120*V
                        assert cost>=target,(a,deg,J,two,trip)
                        checks += 1
    return checks


def apply_catalogue(root,limits,first,second):
    family = root/'integration/families.csv'
    inactive = root/'inactive_recurrence/profiles.csv'
    assert sha256(family.read_bytes()).hexdigest()=='a5a2c813f02a9591e7a1bad53d44b25b51b6f23f055fb6e71788c43c26d4c8ff'
    assert sha256(inactive.read_bytes()).hexdigest()=='8f875ab8c51008625bcce7f5744d27e181a4e656bc2563d0d94b5608337ff459'
    with family.open() as src:
        reader = csv.DictReader(src)
        fields = reader.fieldnames
        rows = [x for x in reader if int(x['E'])>limits.get(int(x['a']),999)]
    assert (len(rows),sum(int(r['records']) for r in rows))==(36,1692)
    for key in sorted({(r['a'],r['E']) for r in rows}):
        hit = [r for r in rows if (r['a'],r['E'])==key]
        print(key, [r['H'] for r in hit],sum(int(r['records']) for r in hit))
    with Path('Order67HallExcluded.csv').open('w',newline='') as out:
        writer = csv.DictWriter(out,fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    with inactive.open() as src:
        rows = [r for r in csv.DictReader(src) if r['reduced']=='1' and int(r['a']) in first]
    excluded = 0
    cuts = []
    for r in rows:
        a,e,mask = (int(r[k]) for k in ('a','e','slack_mask'))
        excluded += e > limits[a]
        t,s,rhs,beta = first[a]
        keep = 0
        for u in range(mask.bit_length()):
            if not mask>>u & 1:
                continue
            zero = positive = False
            for bare in range((5*a-e-u)//2+1):
                K = 5*a-e-u-2*bare
                if not int(r['K_min']) <= K <= int(r['K_max']):
                    continue
                if t*e+s*u+beta*bare>rhs:
                    continue
                if bare==0 and a in second:
                    tt,ss,rr,_ = second[a]
                    if tt*e+ss*u>rr:
                        continue
                if bare:
                    positive = True
                else:
                    zero = True
            if positive or zero:
                keep |= 1<<u
        if mask!=keep:
            cuts.append({**r,'new_slack_mask':keep,'removed_choices':(mask^keep).bit_count()})
    assert excluded==573
    print('Separate inactive table, e alone',excluded)
    print('Full cut: masks changed, emptied, bits removed',len(cuts),
          sum(not r['new_slack_mask'] for r in cuts),sum(r['removed_choices'] for r in cuts))
    with Path('Order67HallSlack.csv').open('w',newline='') as out:
        writer = csv.DictWriter(out,fieldnames=list(cuts[0]))
        writer.writeheader()
        writer.writerows(cuts)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    limits = {}
    first, second = {}, {}
    cases = 0
    for row in base+fine:
        a = row[0]
        advanced = row in fine
        t,s,rhs,beta = run(row,advanced)
        (second if advanced else first)[a] = (t,s,rhs,beta)
        cases += audit_venn(row,advanced)
        if not advanced:
            limits[a] = 2*(rhs//(2*t))
            if a in (26,28,29):
                assert limits[a]*t+beta>rhs
        else:
            assert 2*(rhs//(2*t))==limits[a]-2
            limits[a] -= 2
    assert limits=={25:28,26:32,27:38,28:42,29:48}
    print('Venn cases needing explicit checks',cases)
    if len(sys.argv)>1:
        apply_catalogue(Path(sys.argv[1]),limits,first,second)
