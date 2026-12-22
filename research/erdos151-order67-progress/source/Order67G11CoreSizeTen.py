"""Generate, independently replay, and compare the ten-position decision tree.

By default replay the Lean literals with the Python standard library.
--search reruns the optional enumeration with clang or gcc. --write
regenerates the Lean files. Only the Lean kernel checks are mathematical
dependencies.
"""
import argparse
import ctypes
import itertools
import os
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from struct import iter_unpack

base = Path(__file__).resolve().parent
prefix = "Order67G11CoreSizeTen"
pairs = [(9-i, 9-j) for j in range(10) for i in range(j)]
V = range(10)
index = {(a, b): 1 << i for i, (u, v) in enumerate(pairs)
         for a, b in [(u, v), (v, u)]}
triangles = [sum(index[e] for e in itertools.combinations(t, 2))
             for t in itertools.combinations(V, 3)]
stats = Counter()


# Auxiliary search only, never compiled in the default replay.
search_source = r"""/* Deterministic search for the ten-vertex orientation certificate.
   Emitted in preorder. Zero is a split and the highest set bit tags
   the remaining records. The Python generator replays every leaf. */
typedef unsigned long long U;
#define N 10
#define bit(e) (1ull<<(e))
#define K(x,y) E[x][y]
int sz=0,ti=0,fi=0,fr[46],to[46];
U E[N][N],tri[130],four[220];
void init(){
 for(int j=1;j<N;j++) for(int i=0;i<j;i++){
  fr[sz]=i;to[sz]=j;E[i][j]=E[j][i]=bit(sz);sz++;
  for(int k=0;k<i;k++){
   U t=K(i,j)|K(i,k)|K(k,j);
   tri[ti++]=t;
   for(int l=0;l<k;l++)four[fi++]=t|K(l,k)|K(l,i)|K(l,j);
  }
 }
}
int p[N];
/* Complete a partial lexicographically improving permutation. */
int improve(int idx,int rem,U yes,U no){
 for(int b=rem;b;b&=b-1){
  int i=__builtin_ctz(b), j;
  for(j=0;j<idx;j++){
   U r=K(idx,j),l=K(i,p[j]);
   if(no&r){ if(yes&l){p[idx]=i; int cur=idx+1;for(int f=rem^(1<<i);f;f&=f-1)p[cur++]=__builtin_ctz(f);return 1;} }
   else if(!(yes&l))break;
  }
  if(j==idx){p[idx]=i;if(improve(idx+1,rem^(1<<i),yes,no))return 1;}
 }
 return 0;
}
int pred[N],budget;
/* Branch on an uncovered triangle, choosing a directed red edge.
   Reject red triangles and incompatible pairs of heads immediately. */
int extend(U yes,U no,U red,U *possible,int t,int from) {
 if(!--budget)return 0;
 int i=from;
 while(i<t && (possible[i]&red)) i++;
 if(i==t)return 1;
 for(U ts=possible[i];ts;ts&=ts-1){
  int b=__builtin_ctzll(ts);
  U marked=red|bit(b);
  int k=0;
  while(k<t && (possible[k]&marked)!=possible[k])k++;
  if(k<t)continue;
  for(int d=0;d<2;d++){
   int a=d?to[b]:fr[b],u=d?fr[b]:to[b];
   if(pred[a]!=a)continue;
   int j=0;
   for(;j<N;j++){
    int v=pred[j];
    if(v==j||j==u||v==a||v==u)continue;
    if(!(K(a,j)&no)&&!((K(a,v)|K(j,u))&yes))break;
   }
   if(j!=N)continue;
   pred[a]=u;
   int z=extend(yes,no,marked,possible,t,i+1);
   if(z)return 1;
   pred[a]=a;
   if(!budget)return 0;
  }
 }
 return 0;
}
int witness(U yes,U no,int full){
 U possible[130];
 int t=0;for(int i=0;i<ti;i++) if(!(tri[i]&no))possible[t++]=tri[i];
 for(int i=0;i<N;i++)pred[i]=i;
 budget=full?30000000:3000;
 int ans=extend(yes,no,0,possible,t,0);
 return ans;
}

int len=0;
U* out;
U encode(int* a){
 U m=0;
 for(int i=0;i<N;i++) m|=(U)(9-a[i])<<(4*(9-i));
 return m;
}
/* Prefix pruning order: K4, improved labelling, universal orientation.
   A terminal failure must satisfy the physical obstruction test. */
void rec(U yes,U no,int b){
 if(len>=1999999)return;
 for(int i=0;i<fi;i++)if((four[i]&yes)==four[i]){out[len++]=bit(50)|four[i];return;}
 if(improve(0,(1<<N)-1,yes,no)){out[len++]=bit(51)|encode(p);return;}
 if(b>=sz-12&&witness(yes,no,b==sz)){out[len++]=bit(52)|encode(pred);return;}
 if(b==sz){out[len++]=bit(53)|yes;return;}
 out[len++]=0;
 rec(yes|bit(b),no,b+1);
 rec(yes,no|bit(b),b+1);
}
#ifdef _WIN32
__declspec(dllexport)
#endif
int solve(U *results){
 init();
 out=results;
 rec(7,0,3);
 return len;
}
"""


def compute():
    clang = (shutil.which("clang") or shutil.which("gcc") or
             base/"open-math-agents/.oma/toolchain/bin/clang.exe")
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / ("tree.dll" if os.name == "nt" else "tree.so")
        source = Path(tmp) / "search.c"
        source.write_text(search_source, encoding="utf-8")
        subprocess.run([clang, "-O3", "-shared", *([] if os.name == "nt" else ["-fPIC"]), source,
                        "-o", lib], check=True)
        dll = ctypes.CDLL(str(lib))
        out = (ctypes.c_uint64 * 2000000)()
        dll.solve.argtypes = [ctypes.POINTER(ctypes.c_uint64)]
        size = dll.solve(out)
        if os.name == "nt":
            import _ctypes
            _ctypes.FreeLibrary(dll._handle)
        assert 0 < size < 1999999
        return bytes(out)[:8*size]


def archived_tree():
    """Read preorder records from all generated declarations, without C."""
    # The final byte-for-byte comparison below also checks the initial
    # masks, split indices, block dependencies and all theorem statements.
    defs = {}
    for suffix in ("0", "1", "2", "3", ""):
        text = (base / (prefix + "Data" + suffix + ".lean")).read_text(encoding="utf-8-sig")
        for key, term in re.findall(r"def part(\d+) : Plan :=\n  (.*?)\ntheorem", text, re.S):
            assert int(key) not in defs
            defs[int(key)] = term

    def unfold(key, yes=7, depth=3):
        tokens = iter(defs[key].replace("(", " ").replace(")", " ").split())

        def walk(yes, depth):
            token = next(tokens)
            if token.startswith("part"):
                child = int(token[4:])
                assert child < key
                yield from unfold(child, yes, depth)
            elif token == ".fork":
                assert (int(next(tokens)), int(next(tokens))) == pairs[depth]
                yield 0
                yield from walk(yes | 1 << depth, depth+1)
                yield from walk(yes, depth+1)
            elif token == ".four":
                vertices = [int(next(tokens)) for _ in range(4)]
                yield (1 << 50) | sum(index[e] for e in itertools.combinations(vertices, 2))
            elif token in (".reject", ".leaf"):
                yield (1 << (51 if token == ".reject" else 52)) | int(next(tokens))
            elif token == ".exception":
                yield (1 << 53) | yes
            else:
                raise ValueError(f"Unknown token {token}")

        yield from walk(yes, depth)
        assert next(tokens, None) is None

    return b"".join(w.to_bytes(8, "little") for w in unfold(max(defs)))


def replay(data):
    words = iter_unpack("<Q", data)

    def read(yes=7, no=0, depth=3):
        value = next(words)[0]
        if not value:
            assert depth < len(pairs)
            left = read(yes | 1 << depth, no, depth+1)
            right = read(yes, no | 1 << depth, depth+1)
            stats["split"] += 1
            return (1+left[0]+right[0], depth, left, right)
        j = value.bit_length()-1
        w = value ^ (1 << j)
        if j == 50:
            vertices = sorted({v for i, pair in enumerate(pairs)
                               if w >> i & 1 for v in pair})
            assert len(vertices) == 4
            assert all(index[e] & yes for e in itertools.combinations(vertices, 2))
            stats["four"] += 1
            return (0, "(.four "+" ".join(map(str, vertices))+")")
        if j == 53:
            assert depth == 45 and w == yes
            adj = [{b for b in V if a != b and yes & index[a, b]} for a in V]
            assert sum(len(t) < 5 for t in adj) <= 1
            total = 0
            for a in V:
                peers = [b for b in V if a != b and b not in adj[a]
                         and len(adj[a] & adj[b]) >= 6]
                total += len(adj[a]) + int(not adj[a] or len(peers) >= 2)
            assert total >= 64
            stats["exception"] += 1
            return (0, ".exception")
        p = [(w >> (4*i)) & 15 for i in V]
        assert max(p) < 10
        if j == 51:
            assert sorted(p) == list(V)
            # Strictly improve the most-significant adjacency prefix.
            for i, (a, b) in enumerate(pairs):
                initial = not (no >> i & 1)
                mapped = bool(index[p[a], p[b]] & yes)
                if initial != mapped:
                    assert mapped
                    break
            else:
                raise ValueError("Non-strict relabelling")
            stats["reject"] += 1
            return (0, f"(.reject {w})")
        assert j == 52
        red = sum(index[i, j] for i, j in pairs if p[i] == j or p[j] == i)
        for t in triangles:
            assert t & no or 0 < t & red < t
        for a, b in pairs:
            if p[a] == a or p[b] == b or p[a] == p[b] or index[a, b] & (red | no):
                continue
            assert yes & (index[a, p[b]] | index[b, p[a]])
        stats["leaf"] += 1
        return (0, f"(.leaf {w})")

    tree = read()
    assert next(words, None) is None
    print(stats)
    return tree


def literal(t):
    if t[0] == 0:
        return t[1]
    i, j = pairs[t[1]]
    return f"(.fork {i} {j}\n "+literal(t[2])+"\n "+literal(t[3])+")"


def modules(root):
    parts = [[] for _ in range(4)]
    join = []
    count = 0
    block = 0

    def emit(t, y, n):
        nonlocal count, block
        if t[0] <= 1000:
            destination = parts[min(3, 4*count // root[0])]
            count += t[0]+1
            value = literal(t)
            proof = "by decide +kernel"
        else:
            i, j = pairs[t[1]]
            a = emit(t[2], f"(put {y} {i} {j})", n)
            b = emit(t[3], y, f"(put {n} {i} {j})")
            destination = join
            value = f".fork {i} {j} part{a} part{b}"
            proof = (f"compose (yes := {y}) (no := {n}) (i := {i}) (j := {j}) "
                     f"ok{a} ok{b}")
        block += 1
        destination.append(f"def part{block} : Plan :=\n  {value}\n"
                           f"theorem ok{block} : valid {y} {n} part{block} = true :=\n"
                           f"  {proof}\n")
        return block

    end = emit(root, "initial", "loops")
    header = """
/-! Generated by Order67G11CoreSizeTen.py. Each branch tests a pair
of vertices. Leaf checks reduce in the Lean kernel. -/
namespace Erdos151.Order67.G11Core.Ten
set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
    close = "end Erdos151.Order67.G11Core.Ten\n"
    for i, lines in enumerate(parts):
        yield f"Data{i}", "import "+prefix+"Check\n"+header+"\n".join(lines)+"\n"+close
    deps = "".join(f"import {prefix}Data{i}\n" for i in range(4))
    final = f"""
def plan : Plan := part{end}
theorem plan_valid : valid initial loops plan = true := ok{end}

#print axioms plan_valid
"""
    yield "Data", deps+header+"\n".join(join)+final+close


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--input", type=Path, help="Optional precomputed binary search tree")
    args = ap.parse_args()
    if not __debug__:
        ap.error("verification requires Python assertions")
    if args.input:
        data = args.input.read_bytes()
    elif args.search or args.write:
        data = compute()
    else:
        data = archived_tree()
    tree = replay(data)
    for name, text in modules(tree):
        path = base / (prefix+name+".lean")
        if args.write:
            path.write_text(text, encoding="utf-8", newline="\n")
        if path.read_text(encoding="utf-8-sig") != text:
            raise ValueError(f"Mismatch in {path}")
        print(name, len(text))
