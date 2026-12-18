"""Replay the eleven-heavy numerical certificates in their Lean source form.

Run python3 -B Order67G11ElevenSweep.py /path/to/baseline from output directory.
"""
from pathlib import Path
import csv, json, re, sys

if not __debug__:
    raise SystemExit("Enable Python assertions.")
root = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
sys.path.insert(0, str(root))


def src(key):
    return (root / ("Order67G11" + key + ".lean")).read_text(encoding="utf8")


def integers(block):
    return [int(s) for s in re.findall(r'-?\d+', block)]


spec = "\n".join(src(s) for s in ("NineScan","TenScan","ElevenScan","TwentyFiveRequirements"))
requirements = {name: integers(row) for name, row in re.findall(r"def (req\w+) : .*?:= ⟨(.*)⟩", spec)}
def checklist(family):
    return re.findall(r'^  (\w+) : ((?:Colour)?Fits) x (.*)$', src(family + "Checks"), re.M)


def parse(index, version=11):
    family = {9:"Nine", 10:"Ten", 11:"Eleven"}[version]
    s = src(family + "Region" + str(index))

    def definition(name):
        return s.split("def " + name + " : ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]

    def array(name):
        return json.loads(definition(name).replace("⟨⟨", "[").replace("⟩, ", "], ").replace("⟩,", ",").replace("⟩", "]"))

    label, kind, args = checklist(family)[index - 1]
    colour = kind == "ColourFits"
    arg = args.split()
    mu, nu = integers(definition("L"))
    assert nu == 0 and mu >= 0
    o = dict(version=version, mu=mu, nu=nu, index=index, label=label, colour=colour)
    data = integers(definition("cert"))
    o.update(zip("deletion balance theta core low high".split(), data[:6], strict=True))
    if colour:
        z, ca, cb, st, early = arg if version != 9 else [*arg, "0", "false"]
        f, lower, group = (6, 7666, "ColourLow11") if early == "true" else (10, 12903, "ColourHigh11")
        if version == 9:
            lower, group = 12895, "Colour9"
        weight, square = data[6:]
        assert weight % f == square == o["core"] == 0
        o.update(group=group, scale=weight//f, weight=weight, outside=0, small=False,
                 required=3*(weight//f)*lower, miss=0)
        tail = f"{z} {early}"
        scan = f"Colour.scan 26 cert rho zRate {ca} {cb} {st} lam4 lam5 lam6 {early}"
        if version == 9:
            family = "Seven"
            tail = z
            scan = f"Colour.scan 26 cert rho zRate {ca} {cb}"
    else:
        z, small, ca, cb, st, group = arg
        scale, outside, tri, odd, miss = data[6:]
        assert tri == odd == o["deletion"] == 0
        o.update(group=group, scale=scale, outside=outside, small=(small == "true"), miss=miss)
        o.update(zip("weight energy excess mass short required".split(),
                     [scale*v for v in requirements[group][:6]], strict=True))
        tail = f"{group} {z}"
        scan = f"scan 26 cert rho zRate {group} {small} {ca} {cb} {st} lam4 lam5 lam6 limitRate"
        if version == 9:
            scan = scan.split(" lam6")[0]
            st = "3" if st == "true" else "0"
    assert "theorem scan_valid : " + family + "." + scan + " = true" in s
    assert "population 26 cert zRate " + tail + f" {version} < 0" in s
    o.update(zFloor=int(z), cut126=int(ca), cut128=int(cb), stage=int(st))
    o.update({k: int(v) for k,v in re.findall(r"def (\w+) : Nat := (\d+)", s)})
    if version == 9:
        o.update(lam6=0,limitRate=0)
        assert o["stage"] == 3 or o["lam4"] == o["lam5"] == 0
    o["cap"] = integers(definition("rebate"))[0]
    o["P"] = [array("pricesOther"), array("pricesOther" if colour else "pricesActive")]
    o["rates"] = [array("ratesOther"), array("ratesActive")]
    o["beta"] = array("betaValues")
    return o


def population(o, x, z=None):
    if z is None:
        z = o["zFloor"]
    return (41*o["low"] + 26*o["high"] + 4*o["mu"]*x*(x-1) - o["theta"]*x
            - 21*o["core"] - 8*o["outside"] - o["required"] - o["zRate"]*z)


from Order67G11TriangleSeven import seven_rows
from Order67G11TwentyFourVerify import check_charges, pure, upper_degree
from Order67G11Verify import contacts, profiles, natural

triangle = seven_rows()[12]
triangle[57:59] = [240, 252]


def units(s,t):
    return {1:{4:4,5:5,6:2}, 2:{5:5,6:4}, 3:{4:4,5:3}}.get(s,{}).get(t,0)


def rate(o,t):
    return o["lam" + str(t)] if t in (4,5,6) else 0


def bill(o,f,j,b,t,e,r):
    s = o["stage"]
    amount = 0
    if b == 10 and pure(f,j,b) and units(s,t) and e >= 6 and e-r <= (3 if s == 1 and t == 4 else 4):
        amount += 2*rate(o,t)
    if o["version"] == 11 and f and b == 5 and j == t == 3 and e >= 12:
        amount += 2*o["limitRate"]
    return amount


def check_pairs(o):
    rows = check_charges({k:o[k] for k in ("mu", "nu", "deletion", "P", "rates")})
    assert len(rows) == 316
    assert len(o["beta"]) == 14
    for b,entry in enumerate(o["beta"]):
        assert len(entry) == b+1 and all(0 <= v <= o["cap"] for v in entry)
    assert o["group"] in ("reqHit11","reqHit9") or o["limitRate"] == 0
    assert o["group"] in ("reqNoHit11","reqNoHit10","reqNoHit9") or o["miss"] == 0
    assert min(o["outside"],o["core"],o["scale"]) >= 0
    for (f,j,b,t), (a,c,U,V,M,W,extra) in rows.items():
        assert not f or extra >= o["outside"]
        assert b >= 6 or c >= o["cap"]
        if b <= 8 and not pure(f,j,b):
            assert o["rho"] <= a+c
        if b == 10 and pure(f,j,b):
            assert units(o["stage"],t)*rate(o,t) <= c
        beta = o["beta"][b][t] if b >= 6 else 0
        for (g,k,e,r), (aa,cc,UU,VV,_,WW,_) in rows.items():
            other = o["beta"][e][r] if e >= 6 else 0
            owe1 = a*natural(e-1) + c*natural(e-r-int(b<6)) + beta*(upper_degree(g,k,e)-r)
            owe2 = aa*natural(b-1) + cc*natural(b-t-int(e<6)) + other*(upper_degree(f,j,b)-t)
            paid1 = W if e >= 11 else U if e >= 6 else V
            paid2 = WW if b >= 11 else UU if b >= 6 else VV
            more = bill(o,f,j,b,t,e,r)+bill(o,g,k,e,r,b,t)
            assert 2*(owe1+owe2)+more <= paid1+paid2
    return rows


def local_rows(o, rows):
    version = o["version"]
    credit = max(rows[0,1,10,t][0] for t in range(11))
    for d, b, k, delta, m, _ in profiles(13, 67):
        h, high, heavy = d-b, int(b >= 6), int(b >= 11)
        if k == 0:
            assert h == 0
            delta = 1
        if k+3 <= h:
            moment = (h*(h-1+3*k) + 2*(k+3)-1)//(2*(k+3))
            m = max(m, min(max((3*h+1)//2, 3*k, moment), 2*h-5+(h-3-k)**2))
        assert h*delta <= 2*m <= h*k
        w = natural(k*(h-k)-k*delta)//2
        leaf = (3*natural(h-3) if k+1 == h else 0) + 2*int(h == 2)
        psi = {10:1,11:4,12:9,13:14}.get(b,0) + 3*int(b == 10 and d >= 12) + int(h != 2)
        initial = contacts(13,67,d,b)
        for t in range(b+1):
            if (b+k >= 11 and b-t > 6) or (b+k >= 12 and b-t > 5):
                continue
            if initial > 2*(4*(b-t)+12*t+11*h):
                continue
            raw = 124 if d == b == 10 else initial
            clipped = (128 if d == b == 10 and 0 < o["cut128"] and t <= o["cut128"] else
                       126 if d == b == 10 and 0 < o["cut126"] and t <= o["cut126"] else
                       148 if d == b == 11 and t <= 6 and not (version == 9 and o["colour"]) else
                       146 if d == b == 11 else 166 if d == b == 12 else raw)
            u = min(13, t+2*high)
            active = not o["colour"] and h >= 8 and h-k >= 4
            for f in range(1 + int(active)):
                if f and h == 8 and b == 5 and t <= 2:
                    continue
                j = natural(d-10) if b == 5 else int(not f and 6 <= b < 13 and d == b)
                a,c,U,V,M,W,extra = rows[f,j,b,t]
                z = t*U+(b-t)*V-a*raw+c*(4*(26-high-t)-clipped)+h*M
                if o["small"] or o["colour"]:
                    z -= (90 if o["small"] else 3)*o["scale"]*psi
                if high:
                    z -= 4*o["beta"][b][t]*(41-d+t)
                else:
                    z += o["zRate"]*natural(d-10-t)
                    if d == 13:
                        six = version == 11 or (f and (version == 10 or (b == 5 and t <= 4)))
                        z -= min(natural(a+c-o["rho"]), (6 if six else 2)*a, 6*o["rho"])
                if d == b == 10:
                    s = o["stage"]
                    count = units(s,t)*(2 if s == 1 and o["cut128"] == 5 and t == 6 else 1)
                    z -= 2*(c if s in (1,3) and t <= 3 else count*rate(o,t))
                if d == 13 and b >= 9:
                    z -= 6*(a-heavy*o["mu"])
                z += credit*(10 if b == 11 else 8 if b == 12 else 0)
                left = o["P"][f][natural(2*b+h-1-delta)][u]
                right = o["P"][f][natural(2*b+h-1-k)][u]
                z += h*right if k <= delta else (
                    (h*k-2*m)*left+(2*m-h*delta)*right)//(k-delta)
                z += heavy*o["theta"] + o["weight"]*(3*(d+b)-leaf)
                if version == 10 and b >= 12:
                    z += 5*o["limitRate"]
                if f:
                    z += o["core"]+(h-8)*extra
                    z += o["energy"]*(h-7)+o["excess"]*(h-8)
                    z += o["mass"]*int(h >= 9)+o["short"]*(5-b)
                    z += (o["miss"]-(3 if version == 10 else 6)*o["limitRate"])*int(d == 13 and b == 5 and t == 3)
                    if o["group"] == "reqCold11" and b <= 3:
                        z += 24*o["scale"]*min(h,14-2*b)
                for y in range(h+1):
                    score = z+o["balance"]*(k-y)
                    if o["colour"]:
                        score += o["deletion"]*((67-2*d+2*y)*(100*d-50*h)
                                                - 200*triangle[66-d+k]+100*(w-k))
                    for r in range(t+1):
                        actual = score+r*(W-U)+o["mu"]*(2*r*(1-r)-4*r*heavy)
                        yield (f,d,b,k,t,y,r), actual


def allowed(o, z):
    """G11.Eleven.Allowed at actual Z, with the offer's lower bound on Z."""
    a, c, s = o["cut126"], o["cut128"], o["stage"]
    return (o["zFloor"] <= z and
            (a == 0 or (a == 4 and z < 35) or (a == 6 and z < 29)) and
            (c == 0 or (c == 4 and z < 29) or (c == 5 and z < 24) or (c == 6 and z < 20)) and
            (s == 0 or (s == 3 and z < 23) or (s == 1 and a == 6 and c in (5,6) and z < 23)
                    or (s == 2 and a == 6 and c == 4 and z < 29)))


def bucket(key):
    b = key[2]
    return (b >= 6) + (b >= 11)


def witness(key):
    return " ".join(map(str,key))


def analyse(o):
    rows = check_pairs(o)
    best = [None,None,None]
    keys = [[],[],[]]
    domain = set()
    for key, val in local_rows(o,rows):
        domain.add(key[:-1])
        i = bucket(key)
        if best[i] is None or val > best[i]:
            best[i] = val
            keys[i] = []
        if val == best[i]:
            keys[i].append(key)
    assert [sum(key[0] == f for key in domain) for f in (0,1)] == [6800,0 if o["colour"] else 1631]
    assert (best[0],max(best[1:])) == (o["low"],o["high"])
    o["loss"] = [o["high"]-v for v in best[1:]]
    return best,keys


def split(o,x,z=None):
    return population(o,x,z) - (26-x)*o["loss"][0] - x*o["loss"][1]


def write_csv(name,header,data):
    with open(name, "w", encoding="utf8", newline="") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow(header.split())
        out.writerows(data)


def regressions():
    for version, family, n, target in ((9,"Nine",25,(-1088112,9,18)),(10,"Ten",34,(-870703,10,28))):
        assert len(checklist(family)) == n
        group_names, coverage, vals = set(), set(), []
        for index in range(1,n+1):
            o = parse(index,version)
            analyse(o)
            group = "reqM0" if o["group"] == "reqMid9" else o["group"]
            group_names.add(group)
            for z in range(124):
                if allowed(o,z):
                    coverage.add((group,z))
            for x in (range(10) if version == 9 else [10]):
                vals.append((population(o,x),x,index))
        assert len(group_names) == (7 if version == 9 else 10)
        assert len(coverage) == len(group_names)*124
        assert max(vals) == target
        print(f"{family} replay checked {n} offers, maximum {target[0]} at X={target[1]} in region {target[2]}.")


def main():
    regressions()
    assert len(checklist("Eleven")) == 38
    offers = [parse(i) for i in range(1,39)]
    groups = list(dict.fromkeys(o["group"] for o in offers))
    assert len(groups) == 12
    # At H=26 there are 41 lows. Each contributes at most 3 to Z.
    Z = range(124)
    for group in groups:
        for z in Z:
            assert sum(o["group"] == group and allowed(o,z) for o in offers) == 1
    certs, witnesses = [], []
    for o in offers:
        best, keys = analyse(o)
        for i, tag in enumerate(("low", "middle", "heavy")):
            for key in keys[i]:
                witnesses.append([o["index"],o["label"],tag,best[i],*key])
        o["example"] = [witness(k[0]) for k in keys]
        zz = [z for z in Z if allowed(o,z)]
        assert zz == list(range(o["zFloor"],zz[-1]+1))
        o["zMax"] = zz[-1]
        certs.append([o[k] for k in ("index","label","group","zFloor","zMax","cut126","cut128",
                       "stage","scale","weight","required","outside","core","zRate","mu","theta")]+best)
    write_csv("elevenOffers.csv",
              "region label group zFloor zMax cut126 cut128 stage scale weight required outside core zRate mu theta lowMax middleMax heavyMax",
              certs)
    write_csv("elevenExtrema.csv", "region label class max f d b k t y r", witnesses)
    table, summary, residual = [], [], []
    for x in range(8,27):
        vals = []
        for o in offers:
            v = population(o,x)
            a = split(o,x)
            vals.append((v,o["index"],a))
            remaining = [z for z in Z if allowed(o,z) and split(o,x,z) >= 0]
            if remaining:
                assert remaining == list(range(o["zFloor"],remaining[-1]+1))
                residual.append([x,o["index"],o["label"],o["zFloor"],remaining[-1],a,split(o,x,remaining[-1])])
            table.append([x,o["index"],o["label"],o["zFloor"],o["zMax"],v,-v,max(0,v+1),a,*o["example"]])
        v, i, _ = max(vals)
        s, j = max((a,l) for _,l,a in vals)
        assert x > 11 or v < 0
        count = sum(q>=0 for q,_,_ in vals)
        summary.append([x,count,i,v,-v,j,s])
        print("X=%2d  failed %2d/38  max %10d  region %2d  class split max %10d" % (x,count,v,i,s))
    assert max((row[5],row[0],row[1]) for row in table if row[0]<=11) == (-500057,11,20)
    assert max((population(o,12,z),o["index"],z) for z in Z if z>=26 for o in offers
               if allowed(o,z)) == (-956059,13,26)
    assert max((population(o,12,25),o["index"]) for o in offers if allowed(o,25)) == (6343219,13)
    assert len(table)==722 and summary[4][1:4] == [18,20,34952144]
    write_csv("elevenSweep.csv", "X region label zFloor zMax maximum margin deficit splitMaximum lowExample middleExample heavyExample", table)
    write_csv("elevenSummary.csv", "X failed worstRegion maximum margin splitRegion splitMaximum", summary)
    write_csv("elevenResidual.csv", "X region label zFloor zLast splitMaximum splitAtLast", residual)
    print("Verified 38 offers, 722 region-population combinations and %d extremal rows." % len(witnesses))


if __name__ == "__main__":
    main()
