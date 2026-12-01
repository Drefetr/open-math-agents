from collections import Counter

def kinds():
    for b in range(6,10):
        for c in range(7):
            if (b,c)==(8,6) or b==c or (b==9 and c>3):
                continue
            h=b-c
            if b==9: vals=((5,c-1),)
            elif (b,c)==(7,6): vals=((1,6),(3,7),(4,8))
            elif (b,c)==(7,3): vals=((0,7),(1,8))
            elif b==7 and c>=4: vals=((1,c+2 if c>=5 else 9),)
            elif b==8: vals=((3,5 if c==5 else c+2),)
            elif (b,c)==(6,4): vals=((0,9),)
            elif (b,c)==(6,5): vals=((0,10),)
            else: vals=((0,13-h),)
            yield from ((b,c,o,l) for o,l in vals)

def rows(c):
    t=9-c
    kn=list(kinds())
    kn.sort(key=lambda x:(6-x[1],-x[0],x[2]))
    def visit(i, r, arr, b,d,o,l,h):
        if b+9*r<59-5*c or d>12 or o>12 or l+11*r<14*t-38:
            return
        if not r:
            cross=h-t
            ex=max(0,cross-2*(13-t))
            sh=max(0,2*(13-t)-cross)
            if b-ex>=59-5*c and d+sh<=12 and o+ex<=12:
                yield arr
            return
        for j in range(i,len(kn)):
            x=kn[j]
            if d+r*(6-x[1])>12: break
            yield from visit(j,r-1,arr+(x,),b+x[0],d+6-x[1],o+x[2],l+x[3],h+x[0]-x[1])
    yield from visit(0,t,(),0,0,0,0,0)

if __name__=='__main__':
    expected = {3: 9, 2: 8, 1: 0, 0: 0}
    for c in reversed(range(4)):
        res=list(rows(c))
        assert len(res) == expected[c]
        assert all(sum(6 if (b,k)==(7,4) else g for b,k,_,g in row) < 14*(9-c)-38 for row in res)
        print(c,len(res),Counter(tuple(sorted(x[0] for x in row)) for row in res))
        for x in res[:12]: print(x)
