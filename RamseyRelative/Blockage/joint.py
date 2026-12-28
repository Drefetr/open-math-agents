"""Replay the two-star criterion of Joint.md on the same hosts as mixed.py."""
from collections import Counter
from itertools import product
from mixed import data, ind, mask, neighbourhood, vertices, v, p, W


def run(extra):
    G,bare,sides=data(extra)
    sets=range(1<<len(G))
    safe=[s for s in sets if ind(bare,s)
          and all(ind(G,G[i] & s) for i in vertices(s))]
    old=[[s for s in sets if not s&1 and ind(h,s)] for h in sides]
    count=Counter()
    wmask=mask(W)
    for exterior in range(256):
        P=exterior<<6 | (3<<14 if extra else 0)
        C=max(s.bit_count() for s in safe if not s & ~(P|63))
        top=[[s for s in f if s.bit_count()==C and not s&~(P|63)] for f in old]
        mixed=[[s for s in f if not s&~(P|wmask) and s&12 and s&48
                and all(s&t for t in top[i])] for i,f in enumerate(old)]
        for s,t in product(*mixed):
            count['pairs']+=1
            common=s&t&wmask
            assert common.bit_count()==1
            a=common.bit_length()-1
            c=(s&wmask^common).bit_length()-1
            assert t & wmask == common | (1<<(c^1))
            B=mask([c,c^1])
            candidates=[]
            for i,h in enumerate(sides):
                X,Y=(s,t) if not i else (t,s)
                z=c^i
                # Also test both trimmed rows. This mode must recheck sets off p.
                U0=common|((X&~h[p] | Y&~sides[1-i][p])&P)
                if ind(h,U0):
                    count['trim independent']+=1
                    for m in top[i]:
                        if m&(U0|2) or m&h[a^1]&P&~neighbourhood(h,U0):
                            continue
                        assert m&63==mask([a^1,z^1]) and m&X&h[p]&P
                    U1=U0|(h[a^1]&P&~neighbourhood(h,U0))
                    if all(m&U1 for m in top[i]):
                        assert ind(h,U1) and not U1&(B|2)
                        assert all(m&(B|2) for m in top[i])
                        count['trim expanded']+=1
                U=common|((X|Y)&P)
                if not ind(h,U):
                    count['incompatible']+=1
                    continue
                count['compatible']+=1
                miss={m for m in top[i] if not m&U}
                lower={m for m in top[i] if m&63==2|B and not m&U}
                upper={m for m in top[i] if m&63==2|(1<<z) and not m&U}
                assert miss==lower|upper
                candidates.append(miss)
                assert all(not ind(sides[1-i],m) for m in upper)
                count['with upper']+=bool(upper)
                count['with lower']+=bool(lower)
                if not miss:
                    count['direct']+=1
                usable=h[a^1]&P&~neighbourhood(h,U)
                expanded=U|usable
                assert ind(h,expanded)
                if all(m&expanded for m in miss):
                    count['expanded']+=1
                    assert not expanded&(B|2) and ind(h,B|2)
                    assert all(m&expanded and m&(B|2) for m in top[i])
                for m in lower:
                    if not h[a^1]&P&m:
                        assert m&P&sides[1-i][a^1]&sides[1-i][z]
            if not extra:
                assert len(candidates) in (0,2)
                if candidates:
                    assert candidates[0]==candidates[1]
    print('Two-sign coupling added centres',extra,sorted(count.items()))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    run(False)
    run(True)
