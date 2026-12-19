"""Project all (aa,u,m5,m6,m7,X) at H=42 from the round-two layers.

Use --layers to verify inputs against an integration/RoundTwo.sh --full run.
The Terminal.inc partner rows require a>=27 and E>=38.
"""
import csv
import gzip
import hashlib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / 'integration'
COLUMNS = 'E e D aa u m5 m6 m7 Xmin Xmax tight Xmask'.split()


def specialise():
    raw = (BASE/'Fibre.cpp').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == 'e9474717d74239bc3b5ea996e070a2a52203fa1a269526abe041bc8e3b6b8d4e'
    code = raw.decode()

    def patch(old, new):
        nonlocal code
        assert code.count(old) == 1, old
        code = code.replace(old, new)

    def block(start, stop, new):
        i = code.index(start)
        patch(code[i:code.index(stop,i)],new)

    # Retain all three mixed counts. At r=0 the inactive variables t,z vanish.
    for line in code.splitlines():
        if 'if(any_of(front.' in line or 'front.erase(remove_if(' in line:
            patch(line, '')
    block('            if(any_of(all.', '            all.push_back', '')
    patch('bool search(Row l, Answer &ans,int target=0,bool highest=false){', '''
#include <bitset>
using Hits=bitset<169>;
map<array<int,8>, Hits> rows;
bool search(Row l){
    constexpr int target=0;
    assert(l.H==42 && l.a==25 && l.j==1 && l.tm==1);
''')
    patch('int lo=target?target:l.x;', 'int lo=max(77,l.x);')
    # Each X only needs one witness per (b,u,m5,m6,m7). Test b independently.
    patch('for(auto family:families[l.box]){', '''
            assert(!t && !mix0.v.z && aa>=0 && aahi<=8 && G<=168);
            int pending[169]={};
            Hits *hits[9]={};
            const auto &v=mix0.v;
            for(int b=aa;b<=aahi;b++){
                auto it=closure.find({E,e,D,b,u});
                if(it==closure.end())continue;
                auto [allowed,threshold]=it->second;
                if(!(I(allowed)>>m&1))continue;
                hits[b]=&rows[{E,e,D,b,u,v.f,v.g,v.h}];
                for(int x=max(lower,threshold);x<=G;x++)
                    if(x%2==parity)pending[x]|=1<<b;
            }
            for(auto family:families[l.box]){''')
    block('                for(int x=highest?', '                    int maxp=', '''
                for(int x=low;x<=top;x++){
                    if(!pending[x])continue;
''')
    patch('for(int P=maxp;P>=minp;P--){','for(int P=maxp;P>=minp && pending[x];P--){')
    patch('for(int C=minc;C<=maxc;C++){','for(int C=minc;C<=maxc && pending[x];C++){')
    block('                            int actual=-1,priced=rich;', '                                if(advanced){', '''
                            for(int bits=pending[x];bits;bits&=bits-1){
                                int b=first(bits);
                                int floor=max(rich,5*a-D-2*b-rest);
''')
    block('                                if(floor<=min(end', '                    }\n                }\n            }', '''
                                if(floor>min(end,5*a-D-2*b))continue;
                                bool paid=true;
                                for(auto [base,slope]:due[m])
                                    if(base+slope*floor>Wide(x)*scale){paid=false;break;}
                                if(!paid)continue;
                                hits[b]->set(x);
                                pending[x]^=1<<b;
                                found=true;
                            }
                        }
''')
    # Keep the audited layer readers. Omit the predecessor join entirely.
    block('    assert(argc==5 || argc==9);','    advanced=(argc>=6);', '    assert(argc==9);\n')
    block('    out<<"H,a,E,D,e,j,X','    Row l;',r'''    out<<"E,e,D,aa,u,m5,m6,m7,Xs\n";
    int total=0,live=0;
''')
    code = code[:code.index('        if(l.H!=last)')] + r'''
        if(l.H!=42 || l.e>28)continue;
        total++;
        live+=search(l);
    }
    cerr<<total<<" input records, "<<live<<" live at H=42\n";
    assert(live==727);
    for(auto &[k,xs]:rows)if(xs.any()){
        for(int v:k)out<<v<<',';
        out<<xs<<'\n';
    }
    assert(out);
}
'''
    return code


NAMES = ('newrules', 'prices', 'next', 'trueE', 'rates')
# Hash the uncompressed files, with boundaries, for portable replay.
DIGEST = 'a6cf6360eeaca68c46ad7558d393bfb063c5f214f00b838c382ef04c76910e10'


def extract(layers):
    """Take the relevant numerical inputs from full RoundTwo.sh layers."""
    manifest = {file:digest for digest,file in
                (line.split() for line in (BASE/'Layer.sha256').read_text().splitlines())}
    def load(name):
        raw = (layers/name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == manifest[name], name
        return raw.decode('ascii').splitlines()

    # Omit the other orders and unused family boxes. Renumber box ids
    # consecutively, preserving each row's actual five family coefficients.
    boxes, ids, selected = {}, {}, []
    for line in load('next'):
        if line.startswith('0 '):
            _,index,values = line.split(' ',2)
            boxes[index] = values
        elif line.startswith('42 '):
            parts = line.split()
            if int(parts[4])>28:
                continue
            index = parts[21]
            if index not in ids:
                ids[index] = str(len(ids))
                selected.append(f'0 {ids[index]} {boxes[index]}')
            parts[21] = ids[index]
            selected.append(' '.join(parts))

    result = {'next': selected,
              'newrules': [line for line in load('newrules')
                         if line.startswith(('l ', 'd 25 ', 'c 25 ', 'r 42 25 '))]}
    for name in ('prices', 'trueE', 'rates'):
        result[name] = [line for line in load(name)
                        if line.startswith('25 ') and 16<=int(line.split()[1])<=28]
    return b'\0'.join(('\n'.join(result[name])+'\n').encode('ascii') for name in NAMES)


def execute(packed):
    assert hashlib.sha256(packed).hexdigest() == DIGEST
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        parts = packed.split(b'\0')
        assert len(parts)==len(NAMES)
        for name,part in zip(NAMES,parts):
            (tmp/name).write_bytes(part)
        source = tmp / 'enumerate.cpp'
        binary = tmp / 'enumerate'
        source.write_text(specialise())
        subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-O3',source,'-o',binary],check=True)
        table = tmp/'histograms.csv'
        subprocess.run([binary, *(tmp/name for name in NAMES[:3]), table,
                        tmp/'trueE', '-', '-', tmp/'rates'], check=True)
        with table.open() as f:
            for row in csv.DictReader(f):
                key = tuple(int(row[k]) for k in COLUMNS[:8])
                bits = int(row['Xs'],2)
                E,e,D,b,u,f5,f6,f7 = key
                m = f5 + f6 + f7
                c = D-e-u
                assert 0 <= 5*f5+4*f6+3*f7 <= c <= 5*f5+6*f6+7*f7
                assert (5*f5+6*f6+7*f7-c)%2 == 0
                assert not m or 3*m+2 <= c
                assert e != 28 or (D==28 and not (b or u or m))
                assert (bits & -bits).bit_length()-1 >= E+62
                yield (*key,(bits & -bits).bit_length()-1,bits.bit_length()-1,
                       (bits>>(E+62))&1,bits)


def replay(packed,output):
    with gzip.open(BASE/'Latest.csv.gz','rt') as f:
        expected = {(int(v['E']),int(v['e']),int(v['D'])):
                        (int(v['X']),int(v['Xmax']),int(v['near']))
                    for v in csv.DictReader(f) if v['H']=='42' and int(v['e'])<=28}
    result = list(execute(packed))
    assert len(result) == len({row[:8] for row in result})
    union = {}
    for row in result:
        key = row[:3]
        union[key] = union.get(key,0) | row[-1]
    assert len(expected)==727 and set(expected)==set(union)
    for key,bits in union.items():
        assert ((bits & -bits).bit_length()-1,bits.bit_length()-1,(bits>>67)&16383)==expected[key], key
    print('H=42 histograms',len(result),'tight',sum(row[-2] for row in result))
    with output.open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(COLUMNS)
        writer.writerows(result)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--layers', type=Path,
                        help='Also regenerate and compare the packed input from full round-two layers')
    args = parser.parse_args()
    source = gzip.decompress((HERE/'Layers42.dat.gz').read_bytes())
    if args.layers:
        assert extract(args.layers)==source
    replay(source,args.output)
