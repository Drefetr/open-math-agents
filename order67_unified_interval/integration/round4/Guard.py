"""Check whether the pair-budget lookup in Saturation/Profiles.cpp is reached.

Run python3 -B integration/round4/Guard.py from order67_unified_interval.
At line 216 the ternary reads pa[0] when k3>0, even when multiplied by
k2=0. A safe general replacement is (k3&&k2?k2*groups[2][pa[0]].cost:0).

Only the initial (bare,k3,k2)=(1,4,0) decomposition needs checking. The
other decompositions start with pairs and take all triples before pairs.
While k2>0 the loop already breaks on pa.empty(). With k3=0 the ternary
selects zero. Here pa2 is deliberately empty after the first triple.
Count every recursive call with k3>0 and separate those reaching the
lookup after all preceding rejections, including add(a,1). The injected
assertion runs immediately before the original expression, which is left
unchanged. OneBare.cpp also checks this base family independently.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "hall/edge111/Saturation/Profiles.cpp"
EXPECTED = 'bare 1 size 8 classes 1348 groups 440951/1313 6130/311 0/0 residual excess visits 0 1348 0 5998 0 0 0 0 0 0'


def checked_source():
    source = SOURCE.read_bytes()
    assert sha256(source).hexdigest() == "45ad82ea0be28c57109c1130a3bf9b8a6776643b3802e26ec369e20c17db791a"
    body = source.decode()
    for start, replacement in [
            ("for(bare=0;", "for(bare=1;"),
            ("for(int k3=0;k3<=target/2;k3++)", "for(int k3=4;k3<=target/2;k3++)"),
            ("int firstBase=", "long long calls[5]{}, reads[5]{}; int firstBase="),
            ("int depth=2*k3+k2;", "int depth=2*k3+k2; assert(!k2); ++calls[k3];"),
            ("if(add(a,1)){", "if(add(a,1)){ assert(k3 && depth>1 && !pa.empty()); ++reads[k3];"),
            ("classes[n]=0;", 'for(int j=4;j>0;--j) cout<<"k3 "<<j<<" calls "<<calls[j]<<" lookups "<<reads[j]<<endl; classes[n]=0;')]:
        assert body.count(start) == 1
        body = body.replace(start, replacement)
    return body


def main():
    with TemporaryDirectory(dir=HERE) as tmp:
        exe = Path(tmp) / "guard"
        subprocess.run(["g++", "-std=c++17", "-O3", "-D_GLIBCXX_ASSERTIONS",
                        "-x", "c++", "-", "-o", exe], input=checked_source(), text=True, check=True)
        rows = subprocess.check_output([exe], text=True, stderr=subprocess.PIPE).splitlines()
    print(*rows, sep="\n")
    assert rows == [EXPECTED,
                    "k3 4 calls 1348 lookups 5998",
                    "k3 3 calls 5998 lookups 0",
                    "k3 2 calls 0 lookups 0",
                    "k3 1 calls 0 lookups 0"]


if __name__ == "__main__":
    main()
