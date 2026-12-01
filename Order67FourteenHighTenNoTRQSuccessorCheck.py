"""Typed support profiles when R, Q and grade-nine c=3,4 are absent."""

from itertools import combinations_with_replacement
from collections import Counter

def kinds(old):
    for b in range(6, 10):
        for c in range(7):
            if (b,c)==(8,6) or (old and b==c) or (b==9 and c>2):
                continue
            h=b-c
            if b==9: vals=((5,c-1),)
            elif (b,c)==(7,6): vals=((1,6),(3,7),(4,8))
            elif (b,c)==(7,3): vals=((0,7),(1,8))
            elif b==7 and c>=4: vals=((1,c+2 if c>=5 else 9),)
            elif b==8 and (old or c>=3): vals=((3,5 if c==5 else c+2),)
            elif b==8: vals=((0,c+5),)
            elif (b,c)==(6,4): vals=((0,9),)
            elif (b,c)==(6,5): vals=((0,10),)
            elif (b,c)==(6,6): vals=((0,11),)
            else: vals=((0,13-h),)
            yield from ((b,c,o,l,int(old)) for o,l in vals)

def marked_profiles(c):
    for r,f in ((0,8),) if c==0 else ((0,8),(1,7)):
        for new_count in range(3):
            t=f+new_count
            if t>10-r:
                continue
            min_b=19+5*t
            dmax=15-t-r
            gmin=15*t+r-64
            slack_max=3-2*r
            old_t=sorted(kinds(True), key=lambda x:(x[0],x[1],x[2]))
            new_t=sorted(kinds(False), key=lambda x:(x[0],x[1],x[2]))
            for new in combinations_with_replacement(new_t,new_count):
                b0=sum(x[0] for x in new)
                d0=sum(6-x[1] for x in new)
                o0=sum(x[2] for x in new)
                g0=sum(x[3] for x in new)
                s0=36*new_count-4*b0+d0-g0
                def seek(cursor,left,a,b,d,o,g,s):
                    if b+9*left<min_b or b+6*left>min_b or d>dmax or o>30 or s>slack_max:
                        return
                    if left==0:
                        hh=b-sum(x[1] for x in a)-sum(x[1] for x in new)
                        cross=hh-f
                        if (b==min_b and g>=gmin and cross<=2*(13-t) and
                            d+2*(13-t)-cross<=dmax):
                            yield a+new
                        return
                    for i in range(cursor,len(old_t)):
                        x=old_t[i]
                        yield from seek(i,left-1,a+(x,),b+x[0],d+6-x[1],o+x[2],g+x[3],
                                        s+36-4*x[0]+6-x[1]-x[3])
                for row in seek(0,f,(),b0,d0,o0,g0,s0):
                    yield r,f,t,row

if __name__=='__main__':
    for c in (0,1):
        res=list(marked_profiles(c))
        assert len(res) == {0: 43, 1: 61}[c]
        assert all(t < 10 and (r,t) != (1,9) for r,f,t,row in res)
        print(c,len(res),Counter(x[:3] for x in res))
        for x in res[:25]: print(x)
