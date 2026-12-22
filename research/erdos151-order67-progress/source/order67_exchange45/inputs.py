from pathlib import Path
import sys
sys.path.insert(0,'../order67_exclude45')
from make_extensions import graph6_from_code, main

def convert(source, dest, n, index):
    lines=Path(source).read_text().splitlines()
    Path(dest).write_text(''.join(graph6_from_code(n,int(line.split()[index]))+'\n' for line in lines))

if __name__=='__main__':
    out=Path(sys.argv[1])
    exc='../order67_exclude45/residual11_exc.txt'
    main([exc],out/'ext')
    convert(exc,out/'eleven',11,1)
    convert('../order67_exclude45/residual12_retained.txt',out/'four',12,0)
    convert('residual10pivot.txt',out/'ten',11,0)
