"""Intersect the signed projection and contact prices at common marked sums."""
import gzip
import json
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions")

here = Path(__file__).resolve().parent
base = here.parents[1]
sys.path.insert(0, str(base / "integration" / "round5"))
import Wide
from Contact import allowed, domain


def fine(hist, prices=None):
    """Aggregate only over identities invisible to the new prices."""
    if prices is None:
        data = json.loads(gzip.decompress((here / "Contact.json.gz").read_bytes()))
        prices = {tuple(g): p for g, p in data}
        assert len(prices) == len(data)
    masks = defaultdict(int)
    for (r, m), points in domain(hist).items():
        for ec, D, X, S, T, u, ext, e in allowed((r, m), points, prices[r, m]):
            c = ec - e
            assert c >= 0 and D == e+c+u and ext == ec+S+T
            masks[30-r, e, D, c, m, S, T] |= 1 << X
    return dict(sorted(masks.items()))


def source(audit):
    # Use the verified historical prefix. No source changes on disk.
    src = Wide.prefix()

    def edit(old, new):
        nonlocal src
        assert src.count(old) == 1, old
        src = src.replace(old, new)

    edit("using Key=array<int,3>;", """using Key=array<int,3>;
map<array<int,4>,I> permits;
I selected;
bool admitted(int c,int m,int S,int T){
    auto it=permits.find({c,m,S,T});
    return it!=permits.end() && (it->second & selected);
}""")
    if audit:
        # Filter BEFORE either comparison and invalidate both caches for each bit.
        edit("if(S+T<c", "if(!admitted(c,m,S,T))continue;\n            if(S+T<c")
    else:
        # Alternatively retain all potential mixed histograms and filter LATE.
        # The minima within a fixed inactive-debt parity do not change S or T.
        for begin, end in [("if(any_of(front.", "))continue;"),
                           ("front.erase(remove_if(", "front.end());"),
                           ("if(any_of(all.", "))continue;")]:
            assert src.count(begin) == 1
            start = src.index(begin)
            stop = src.index(end, start) + len(end)
            edit(src[start:stop], "")
        edit("int m=mix0.m,t=mix0.t;", """int m=mix0.m,t=mix0.t;
            auto v=mix0.v;
            if(!admitted(c,m,8*r+v.z,5*v.f+6*v.g+7*v.h))continue;""")

    original = (Wide.BASE / "Fibre.cpp").read_text()
    src += "    map<array<int,6>,Row> roster;\n"
    src += original[original.index("    Row l;\n    while(input>>l.H)"):
                    original.index("        if(l.H!=last)")]
    src += r"""
        assert(roster.emplace(array<int,6>{l.H,l.a,l.E,l.D,l.e,l.j},l).second);
    }
    assert(input.eof() && roster.size()==34091);
    array<int,6> key;
    while(cin>>key[0]){
        for(int j=1;j<6;j++)cin>>key[j];
        l=roster.at(key);
        int count;
        cin>>count;
        assert(cin && l.H==37 && l.a>=27 && l.a<=30 && count>=0);
        permits.clear();
        I tests=0, answer=0;
        for(int i=0;i<count;i++){
            int c,m,S,T;
            I bits;
            cin>>c>>m>>S>>T>>bits;
            assert(cin && bits>0 && c>=0 && c<=l.D-l.e);
            assert(permits.emplace(array<int,4>{c,m,S,T},bits).second);
            tests|=bits;
        }
        for(I bits=tests;bits;bits&=bits-1){
            selected=bits&-bits;
            if(AUDIT){mixed.clear();memo.clear();}
            int target=77+first(selected);
            Answer v{};
            if(!search(l,v,target))continue;
            auto b=v.v;
            assert(v.x==target && admitted(l.D-l.e-v.u,v.m,8*(30-l.a)+b.z,5*b.f+6*b.g+7*b.h));
            answer|=selected;
        }
        out<<answer<<'\n';
    }
    assert(cin.eof() && out);
}
"""
    return src.replace("AUDIT", "true" if audit else "false")


def replay(hist, fine, refine=None, audit=False):
    """The optional callback refine(key,c,m,S,T,mask) may only clear bits."""
    grouped = defaultdict(list)
    for (a, e, D, c, m, S, T), mask in fine.items():
        grouped[a, e, D].append((c, m, S, T, mask))
    packed = gzip.decompress((Wide.HERE / "Wide.dat.gz").read_bytes())
    assert Wide.sha(packed) == Wide.CACHE
    with TemporaryDirectory() as tmp:
        b = Path(tmp)
        for name, data in zip(Wide.PARTS, packed.split(b"\0"), strict=True):
            (b / name).write_bytes(data)
        (b / "empty").touch()
        (b / "joined.cpp").write_text(source(audit))
        subprocess.run(["g++", "-O3", "-std=c++17", b / "joined.cpp", "-o", b / "joined"], check=True)
        with (b / "query").open("w") as f:
            for k in hist:
                H, a, E, D, e, j = k
                assert H == 37 and 0 <= hist[k] < 1 << 139 and not hist[k] % (1 << 77)
                cases = []
                for c, m, S, T, mask in grouped[a, e, D]:
                    x = hist[k] & mask
                    if x and refine is not None:
                        y = refine(k, c, m, S, T, x)
                        assert isinstance(y, int) and 0 <= y and not y & ~x
                        x = y
                    if x:
                        cases.append((c, m, S, T, x >> 77))
                print(*k, len(cases), file=f)
                for v in cases:
                    print(*v, file=f)
        args = ("joined", "newrules", "prices", "next", "raw", "trueE", "empty",
                "unused", "rates", "partner.lines", "prices.hall", "empty", "pts")
        with (b / "query").open() as f:
            subprocess.run([b / n for n in args], check=True, stdin=f)
        with (b / "raw").open() as f:
            result = {k: int(v) << 77 for k, v in zip(hist, f, strict=True)}
        assert all(0 <= v and not v & ~hist[k] for k, v in result.items())
        return result
