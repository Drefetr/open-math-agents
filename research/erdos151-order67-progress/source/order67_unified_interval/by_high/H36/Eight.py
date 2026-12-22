"""Independent local exclusion for eight or more doubles. See Eight.md."""
from itertools import product
from Incidence import floor


def check():
    triples=0
    assert {floor(13-h,h,8) for h in range(8,14)}=={186}
    for degrees in product(range(8,14),repeat=3):
        maxima=[]
        for h in degrees:
            # The other two zeros are mandatory marked neighbours.
            debit=sum(degrees)-h-16
            options=[]
            for t in range(min(1,13-h)+1):
                R=13-h-t
                upper=17*h+8*R+24*t-186-debit
                for r in range(9):
                    m=max(0,8-r-R)
                    edges=max(h,3+2*r+m+(m+1)//2)
                    if 2*edges<=upper:
                        options.append(r)
            if not options:
                break
            maxima.append(max(options))
        else:
            triples+=1
            assert degrees==(12,12,12) and maxima==[4,4,4]
            assert sum(maxima)<16
    assert triples==1
    print('Eight doubles impossible. At most 12 repeated contacts versus 16 required.')


if __name__=='__main__':
    check()
