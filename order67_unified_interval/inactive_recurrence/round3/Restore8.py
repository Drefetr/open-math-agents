"""Replay the order-seven base with eighteen private contacts, using RestoreOne."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def specialise():
    source = (HERE.parent/'closure43'/'RestoreOne.cpp').read_bytes()
    assert sha256(source).hexdigest() == '2b39b09d6df35069cff9868528662ae35388387e5c60dde0a07e852df5dfcb2e'
    code = source.decode()

    def patch(a, b):
        nonlocal code
        assert code.count(a) == 1
        code = code.replace(a, b)

    # Eighteen private positions in at most eight independent groups.
    # The compatibility and capacity tests are unchanged.
    patch("for(int i=2*bare;i<n;i++)", "for(int i=0;i<n;i++)")
    patch('visited[12][10]', 'visited[12][11]')
    patch('int target=(n==9 ? 3+bare : 8+bare);', 'int target=10;')
    patch('if(n>=8)residual(n,sets);', 'if(n==7){residual(n,sets);return;}')
    code = code[:code.index('int main()')] + r"""
int main(){
    bare=0;
    enumerate(0,{0});
    assert(classes[7]==170 && amount[7][2]==120139 && amount[7][3]==37626);
    assert(!amount[7][4] && !visited[7][0]);
    cout<<"order 7, bases "<<classes[7]<<", pairs "<<amount[7][2]
        <<", triples "<<amount[7][3]<<", quads "<<amount[7][4]<<endl;
    cout<<"visits by remaining excess (10 to 0)";
    for(int i=10;i>=0;--i)cout<<" "<<visited[7][i];
    cout<<endl;
}
"""
    return code


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp)/'Restore8.cpp'
        exe = Path(tmp)/'restore8'
        src.write_text(specialise())
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',src,'-o',exe],check=True)
        subprocess.run([exe],check=True)
