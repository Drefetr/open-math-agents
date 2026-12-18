"""Independent replay of the short degree trade-offs. No solver."""
from functools import lru_cache

F = (0, 324, 310, 296, 282, 270, 256, 243, 231, 219, 208)
T12 = (104,112,120,128,136,146,157,167,178,190,201,213,225,237,250,261,
       275,289,303,319,334,350,365)  # 43 to 65


def terminal(y):
    """Residual T13 using an assumed lower bound y on original Y."""
    result = list(F)
    for j in range(1,len(F)):
        n = 67-j
        for c in range(35,70):
            vals = [2*(i*i+T12[n-1-i-43])+(c-n)*i for i in range(14)]
            d = min(vals)
            z = min((vals[i]-d)//(i-10) for i in (11,12,13))
            result[j] = max(result[j], (n*d+z*max(0,y-5*j)+2*c-1)//(2*c))
    return tuple(result)


TERMINAL = terminal(0)


def contact(d, b):
    # G11StrongContact at n=67, s=13
    caps = [0]
    for j in range(1, 15):
        r = caps[-1] + j + 1
        caps.append(r - (r*j) % 2)
    budget = max(2*(15+(j>1))*(14-d-j) + 2*b*j + (d-b)*caps[j]
                 for j in range(1, 15-d))
    return max(0, 4*(66-d)-budget)


def local():
    for d in range(6, 14):
        for b in range(d+1):
            h, w = d-b, d+b
            if 0 < h < 5:
                continue
            for k in (0, *range(8, h+1)):
                P = h-k-5*(h>0 and not k)-5*(h==5)
                M = 5*(h-k)*(h>=8) - {5:5,6:4,7:1}.get(h,0)
                if k:
                    V = 16*b+(w-4)*k+18*(h-k)-contact(d,b)
                    assert V <= 6-11*(k-8)-(k-8)*(k-9)
                    assert 6*w+P <= 108-6*(k-8)-5*(5-b-(k-8))
                    assert 25*w+4*P+M <= 450-25*(k-8)-16*(5-b-(k-8))
                elif b >= 6:
                    assert 6*w+P <= 121+12*max(0,b-10)-(b>=10)
                    assert 25*w+4*P+M <= 500+50*max(0,b-10)
                else:
                    assert 6*w+P <= 111
                    assert 25*w+4*P+M <= 502


def minimum(a):
    return 20 if a == 24 else 2*(a//4+1)


def donor(b, p):
    z = {10:17, 11:8, 12:3, 13:0}[b]
    deficit = min(195-14*b, (14-b)*(b-p)+2*z)
    return 2*(b-9)*p - 2*max(0, 8*p-deficit)


@lru_cache(None)
def need(a, E, D, j=0):
    """Lower bound on current width if j vertices have been deleted."""
    assert 24 <= a <= 34 and E % 2 == 0 and E >= minimum(a)
    q = (E+a-1)//a
    options = [(q, 1+(E<a), 16+2*q), (0, 1+max(0, 8-4*E//a), 16),
               (0, 1, 36-2*((2*(D+5*j)-E)//a))]
    best = 0
    for q, cmin, cost in options:
        later = 4*TERMINAL[j+1]
        cost = max(cost, 26-2*(D+5*j-E))
        for c in range(cmin, a-23):
            loss = 8*c + 2*q - 2*(c*c//3)
            assert loss >= 8
            for e in range(minimum(a-c), E-loss+1, 2):
                later = min(later, need(a-c,e,D,j+1))
        best = max(best, cost+later)
    return best


def gap(H, Y):
    gaps = []
    for a in range(24,68-H):
        upper = min((18*a+8*Y)//15, (8*a+12*H+4*Y)//13,
                    (16*a+8*Y)//13, (6*a+12*H+4*Y)//11)
        for E in range(minimum(a), upper+1, 2):
            budget = 121*H + 111*(67-H-a) + 108*a - 6*E + 12*Y - (Y+2)//3
            budget2 = 500*H + 502*(67-H-a) + 450*a - 25*E + 50*Y
            for D in range(E,5*a+1):
                W = need(a,E,D)
                gaps.append(max(6*W-budget+5*(D-E), 25*W-budget2+16*(D-E)))
    return min(gaps, default=None)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    local()
    for b in range(10,14):
        for p in range(18-b):
            g=donor(b,p)
            assert g <= (12,16,18,8)[b-10]
            assert g <= 2*p+8*(b-10)
    targets = (26,25,24,24,24,26,26,26,28,30,32)
    for y, floors in ((0, (22,)*11), (22, targets)):
        TERMINAL = terminal(y)
        need.cache_clear()
        print('Terminal edge floors at Y >=', y, TERMINAL[1:])
        print('H  Y floor  gap at Y-1  n10 upper  n11+n12+n13 lower')
        for H, bound in enumerate(floors,33):
            small = gap(H, bound-1)
            assert small > 0
            minimum_count = (bound+2)//3
            print(H, bound, small, H-minimum_count, minimum_count)
