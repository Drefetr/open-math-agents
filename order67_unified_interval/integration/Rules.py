"""Small auxiliary tables used by the integer projection."""
from Matrix import *
from PureClipping import donor
from ContactPrices import cuts

def write(out):
    n,c=cuts()
    print(n,'local tests for 196 coverage rows')
    with open(out,'w') as f:
        for v in data(PARENT/'inactive_recurrence'/'closure43'/'cuts.csv'):
            if v['H']==42:
                print('l',*(v[k] for k in 'E e D B u mixed_mask X_floor'.split()),file=f)
        from Signed33 import bounds
        for key,maximum in sorted(bounds().items()):
            print('s',*key,maximum,file=f)
        for a in range(24,35):
            for row in c[a]:
                print('c',a,*row,file=f)
            for b in range(10,14):
                for j in range(-18,9,2):
                    v=max(donor(a,b,p,0)-j*p for p in range(18-b))
                    print('d',a,b,j,v,file=f)
        for (H,a),v in caps.items():
            print('r',H,a,*(v[k] for k in 'rich_min k8_min k8_max k9_max k10_max k10up_min k10up_max b8_max'.split()),file=f)
if __name__=='__main__':
    write(sys.argv[1])
