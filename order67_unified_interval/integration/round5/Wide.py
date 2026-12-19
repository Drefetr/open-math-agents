"""Replay all allowed X at a >= 26, including internal gaps."""
import argparse
import csv
import gzip
import hashlib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
R3 = BASE / 'round3'
PARTS = ('newrules', 'prices', 'next', 'trueE', 'rates', 'partner.lines', 'prices.hall')
HALL = '023d990f1252675012360798bc1b42ce5e50cc0d9d2cffba7e78c7e30d5f584e'
SOURCE = '8c206d475fd295901f7b0ecaa99e54a3901d5d4037a2ce2b2ea4aa55f7ffa14a'
CACHE = '670b99daae2896fc8b406876a63a3e40f24e16dbcd73ea531966871608bbf5fa'
MARKER = '    out<<"H,a,E,D,e,j,X,P'

if not __debug__:
    raise RuntimeError('Enable assertions')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path):
    with gzip.open(path, 'rt', newline='') as f:
        rows = csv.reader(f)
        head = next(rows)
        assert head[:6] == 'H a E D e j'.split()
        result = {}
        for line in rows:
            if line[1] == '25':
                continue
            key = tuple(map(int, line[:6]))
            assert 26 <= key[1] <= 33 and 34 <= key[0] <= 41 and key not in result
            result[key] = line
    return head, result


def records():
    h, v1 = load(R3/'v1/Joint.csv.gz')
    assert len(v1) == 34457
    assert (h, v1) == load(R3/'v2/Joint2.csv.gz')
    expected = {k: v for k, v in v1.items() if k[1:3] != (31, 16)}
    assert len(expected) == 34091
    assert (h, expected) == load(R3/'v3/Joint3.csv.gz')
    fields = [h.index(n) for n in ('X', 'Xmax', 'near')]
    old = {k: tuple(int(row[i]) for i in fields) for k, row in expected.items()}
    cols, r4 = load(BASE/'round4/Reduced.csv.gz')
    assert cols[6:] == ['Xmin', 'Xmax', 'near']
    assert old == {k: tuple(map(int, row[6:])) for k, row in r4.items()}
    return old


def pack(layers, old):
    proof = {p: h for h, p in map(str.split, (BASE/'Layer.sha256').read_text().splitlines())}
    proof.update({'partner.lines': '744a119abc2b89432b0a9c7f87c8f05f29096886f3fdd6273102651ed680809f',
                  'prices.hall': 'fdca14d0fa91ec5efa626343a86069d031c67778f2a0c23cdb58381a768fd686',
                  'hall.cpp': HALL})

    def read(name):
        raw = (layers/name).read_bytes()
        assert sha(raw) == proof[name], name
        return raw.decode('ascii')

    assert read('hall.cpp').split(MARKER)[0] == prefix()
    boxes, used, inputs = {}, {}, []
    for line in read('next').splitlines():
        if line.startswith('0 '):
            _, idx, values = line.split(' ', 2)
            assert idx not in boxes
            boxes[idx] = values
        elif tuple(map(int, line.split(' ', 6)[:6])) in old:
            parts = line.split()
            idx = parts[21]
            if idx not in used:
                used[idx] = str(len(used))
                inputs.append(f'0 {used[idx]} {boxes[idx]}')
            parts[21] = used[idx]
            inputs.append(' '.join(parts))
    assert len(inputs) == len(used) + len(old)
    data = {'next': inputs}
    for name, arity in [('prices', 2), ('trueE', 2), ('partner.lines', 2), ('rates', 3)]:
        want = {k[1:1+arity] for k in old}
        data[name] = [line for line in read(name).splitlines()
                      if tuple(map(int, line.split(' ', arity)[:arity])) in want]
    data['prices.hall'] = read('prices.hall').splitlines()
    data['newrules'] = [line for line in read('newrules').splitlines()
                        if line.startswith(('d ', 'c ', 'r '))]
    return b'\0'.join(('\n'.join(data[k])+'\n').encode('ascii') for k in PARTS)


def prefix():
    # Reproduce the Terminal.py and Search.py specialisations up through
    # and including the search and all configuration reads, byte for byte.
    src = (BASE/'Fibre.cpp').read_text().split(MARKER)[0]

    def patch(old, new):
        nonlocal src
        assert src.count(old) == 1
        src = src.replace(old, new)

    patch('bool search(Row', (BASE/'Terminal.inc').read_text()+'\n'+
          (R3/'Hall.inc').read_text()+'\nbool search(Row')
    patch('assert(argc==5 || argc==9);',
          'assert(argc==13); loadHall(argv[10],argv[11],argv[12]); argc-=3; cerr<<loadLines(argv[9])<<" partner lines"<<endl; --argc;')
    patch('int lo=target?target:l.x;',
          'if(target && target<77)return false;\n    int lo=target?target:max(l.x,77);')
    patch('int aa=ceilpos(5*a-e-u-l.k1,2)',
          'if(H==33 && (a!=34 || e!=18 || E!=18 || D>23 || c))continue;\n        int aa=ceilpos(5*a-e-u-l.k1,2)')
    patch('if(advanced && H==42 && e==28){','''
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
    patch('int charge[44];', 'Partners partners[44]; int charge[44];')
    patch('charge[m]=ceiling(bound,scale);',
          'charge[m]=max(ceiling(bound,scale),partners[m].prepare(l,c,u,m,parity));')
    patch('if(actual<0)continue;',
          'if(actual<0 || !partners[m].passes(E,H-m,rich,cnt,x))continue;')
    patch('if(fail || aa>aahi)continue;', '''if(fail || aa>aahi)continue;
        if(fixedAA>=0){aa=max(aa,fixedAA); aahi=min(aahi,fixedAA);}
        unsigned long long allow=0;
        for(int b=aa;b<=aahi;b++){
            assert(b<64);
            if(hallOK(a,e,b,u,c))allow|=1ULL<<b;
        }
        if(!allow)continue;''')
    patch('for(auto &mix0:mix){','''for(auto &mix0:mix){
            if(fixedM>=0 && mix0.m!=fixedM)continue;''')
    patch('if(advanced && H==42){','''if(!(allow>>b&1))continue;
                                if(advanced && H==42){''')
    assert sha(src.encode()) == SOURCE
    return src


def scan(work, packed):
    for name, part in zip(PARTS, packed.split(b'\0'), strict=True):
        (work/name).write_bytes(part)
    (work/'empty').touch()
    original = (BASE/'Fibre.cpp').read_text()
    code = prefix() + original[original.index('    Row l;\n    while(input>>l.H)'):
                               original.index('        if(l.H!=last)')] + r'''
        assert(26<=l.a && l.a<=33 && 34<=l.H && l.H<=41);
        assert(l.X>=77 && l.X<=4*l.H);
        out<<l.H<<","<<l.a<<","<<l.E<<","<<l.D<<","<<l.e<<","<<l.j<<",";
        for(int x=l.X;x>=77;--x){
            Answer v{};
            bool allowed=search(l,v,x);
            assert(!allowed || v.x==x);
            out<<int(allowed);
        }
        out<<'\n';
    }
    assert(input.eof() && out);
}
'''
    (work/'wide.cpp').write_text(code)
    subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',work/'wide.cpp','-o',work/'wide'], check=True)
    subprocess.run([work/n for n in ['wide','newrules','prices','next','raw','trueE','empty',
                                     'unused','rates','partner.lines','prices.hall','empty','pts']], check=True)


def verify(work, old, out):
    masks = {}
    with (work/'raw').open() as f:
        for *key, bits in csv.reader(f):
            key = tuple(map(int, key))
            assert key not in masks
            v = int(bits, 2) << 77
            assert v and old[key] == ((v & -v).bit_length()-1, v.bit_length()-1, (v >> 67) & 16383)
            masks[key] = v
    assert masks.keys() == old.keys()
    pairs = sum(x.bit_count() for x in masks.values())
    gaps = [hi-lo+1-masks[k].bit_count() for k, (lo, hi, _) in old.items()]
    result = len(masks), pairs, sum(bool(g) for g in gaps), sum(gaps)
    assert result == (34091, 411775, 1669, 1705)
    print('a>=26 records, X pairs, noninterval masks, missing internal values', *result)
    txt = 'H,a,E,D,e,j,Xmask\n'+''.join(','.join(map(str, (*k, masks[k])))+'\n' for k in sorted(masks))
    assert sha(txt.encode()) == '7d28189e1e0c5929abf72f7e0926dae95052695ac77667ddd71d737311612932'
    (out/'Wide.csv.gz').write_bytes(gzip.compress(txt.encode(),mtime=0))


def main(out, layers):
    old = records()
    raw = gzip.decompress((HERE/'Wide.dat.gz').read_bytes())
    assert sha(raw) == CACHE
    if layers is not None:
        assert pack(layers, old) == raw
        print('Packed data match historical layers')
    out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.resolve()) as scratch:
        work = Path(scratch)
        scan(work, raw)
        verify(work, old, out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--layers', type=Path)
    args = parser.parse_args()
    main(args.out, args.layers)
