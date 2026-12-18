"""Replay PureReduction.md together with the same-directory colour checker."""
from fractions import Fraction
from ColourSelection import profile, verify


def pure_score(b, h, j, star):
    # Keep 10/52 instead of 49/52 of the repainting gain.
    score = profile(b,h,j,star)
    if b < 8:
        score -= Fraction(39,4)*max(0,h-7)
    elif b==9 and h==4 and j==0 and not star:
        score += 39
    return score


if __name__ == '__main__':
    verify()
    for b in range(14):
        for h in range(14-b):
            if h == 1:
                continue
            for j in range(h+1 if b>=8 else 1):
                if b>=8 and 2<=h<=4 and j>=h-1:
                    continue
                for star in ([True, False] if h==4 else [False]):
                    s = pure_score(b,h,j,star)
                    assert 2*s <= (-231 if b<6 else 160+91*max(0,b-9)*(h==0))
    print('Reduced pure floors H=30..43',
          [max(0,(231*(67-H)-160*H+90)//91) for H in range(30,44)])
