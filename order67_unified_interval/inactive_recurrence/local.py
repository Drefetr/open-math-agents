"""Small vertex inequalities. The original contact floor is an imported input."""
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Enable assertions')


def contacts(d,b):
    caps=[0]
    for i in range(1,15):
        n=caps[-1]+i+1
        caps.append(n-(i*n)%2)
    return max(0,4*(66-d)-max(
        2*(15+(i>1))*(14-d-i)+2*b*i+(d-b)*caps[i] for i in range(1,15-d)))


def check():
    for k in range(8,14):
        for h in range(k,14):
            for b in range(14-h):
                z=k-8
                score=16*b+(2*b+h-4)*k+18*(h-k)-contacts(b+h,b)
                assert score<=6-11*z-z*(z-1)-6*(h-k)-(13-b-h)
    for mode,a in product(range(2),range(22,35)):
        for b in range(6,14):
            for h in range(14-b):
                if 0<h<(5 if mode else 2):continue
                for p,j in product(range(b+1),range(h+1)):
                    g=2*(b-9)*p+(2*b+h-20-(mode and h==5))*j
                    if b>=10:
                        z=(17,8,3,0)[b-10]
                        g-=2*max(0,8*p-min(a-p+z,(14-b)*(b-p)+2*z))
                    assert all(2*g<=2*C+2*v*p+w*j for v,w,C in planes(mode))
    print("Active losses and original and reduced donor bounds verified")


def planes(mode):
    # g <= C + v*p + w*j/2
    return [(0,0,18),(5,-1,3),(8,0,0)] if mode else [(0,6,18),(5,6,3),(8,8,0)]


def second(a,E):
    # Balanced degrees minimise the sum of z(z-1).
    q,r=divmod(E,a)
    return a*q*(q-1)+2*r*q


def floor_E(a):
    return 20 if a==24 else 2*(a//4+1)


@lru_cache(None)
def base(a,e):
    # Retain the best lower bound on 11E + second + 18i + 6*triangle surplus.
    # A fixed e includes i=(e-E)/2 marked edges internal to A outside R.
    return min(11*E+second(a,E)+9*(e-E)+6*(a==24) for E in range(floor_E(a),e+1,2))


def support(rows,mode,H,a,e,D):
    """Return (s_A,m) possibilities and min/max contacts from A to Y."""
    # For each s_A use the largest allowed internal bare count. Smaller ones
    # through zero are retained in this projection.
    for u in range(D-e+1):
        m=D-e-u
        if m==1 or (mode and 0<m<5):continue
        bmax=(5*a-D)//2
        if a==24:bmax=min(bmax,(24-e)//2)
        for t,s,g,y in rows[a]:
            bmax=min(bmax,(y-t*e-s*u-g*m)//(2*t))
        if bmax<0:continue
        for v,w,C in planes(mode):
            room=2*(6*a+C*H+v*(5*a-D)-base(a,e)-6*m-u)+w*m
            # Remaining cost 4v*bAA + 2(8+v)*bAI + (4+w)*mAI.
            if room<0: bmax=-1
            elif v:bmax=min(bmax,room//(4*v))
        if bmax>=0:yield u,m,5*a-e-u-2*bmax,5*a-e-u


if __name__=='__main__':
    check()
