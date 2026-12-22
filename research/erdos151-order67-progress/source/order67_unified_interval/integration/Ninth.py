"""Nine crossing edges, with no external dependencies."""
from collections import Counter
from itertools import combinations, product
from Crossing import exceptions, feasible, graphs, pair, parts


def nine(G):
    n=9
    E=[(i,j) for i,nb in enumerate(G) for j in nb if i<j]
    count=Counter()
    for mask in range(1,1<<len(E)):
        X=[e for t,e in enumerate(E) if not(mask>>t&1)]
        Y=[e for t,e in enumerate(E) if mask>>t&1]
        O,A=parts(n,X),parts(n,Y)
        if max(A.count(i) for i in set(A))>5 or not feasible(G,X,Y,O,A):
            continue
        count['patterns']+=1
        bad=exceptions(n,X,Y,O)
        if not bad:
            continue
        oo=sorted({pair(O[i],O[j]) for i,j in Y})
        if len(oo)==1:
            assert len(Y)==2 and sorted(Counter(O).values())==[4,5]
            count['one']+=1
            continue
        done=False
        for size in [2,3]:
            for center in set(O):
                block=[i for i,e in enumerate(oo) if center in e]
                for B in combinations(block,size):
                    if all(len({colors[k] for k in B})>1 for colors in bad):
                        if size==3:
                            assert O.count(center)+3>=8
                            assert any(len({O[j] for j in range(n) if A[j]==a}&set(sum([oo[i] for i in B],())))==4 for a in set(A))
                        done=True
                        count['same'+str(size)]+=1
                        break
                if done: break
            if done: break
        if not done:
            # A monochromatic OO triangle is forbidden before extension.
            assert len(oo)==3 and len(set(sum(oo,())))==3
            assert all(len(set(colors))==1 for colors in bad)
            count['triangle']+=1
    return count



def one_missing():
    tests=0
    cases=0
    assignments=0
    for n in range(5,8):
        for G in graphs(n):
            edges = [(i,j) for i,nb in enumerate(G) for j in nb if i < j]
            for e in edges:
                regular = [z for z in edges if z!=e]
                count = 1<<len(regular)
                tests += count
                cap=(1<<count)-1
                red=[sum(1<<u for u in range(count) if u >> k & 1) for k in range(len(regular))]
                covered=0
                for s in product((0,1),repeat=n):
                    if s[e[0]]==s[e[1]]:
                        continue
                    ok=cap
                    for k,(i,j) in enumerate(regular):
                        if s[i]==s[j]:
                            ok &= ~red[k] if s[i] else red[k]
                    covered |= ok
                if covered==cap:
                    continue
                cases+=1
                assert n==7 and min(len(G[i]) for i in e)>=3
                # Every four-label restriction of a pentagon is equivalent to 0..3.
                for label in product(range(4),repeat=7):
                    if any(label[i]==label[j] for i,j in edges):
                        continue
                    mask=sum(1<<k for k,(i,j) in enumerate(regular) if abs(label[i]-label[j])==1)
                    assert covered>>mask&1
                    assignments+=1
    return tests,cases,assignments


if __name__=='__main__':
    result=one_missing()
    print('Unsigned tests, exceptional links, four-label assignments',result,flush=True)
    assert result==(22416,1,1248)
    assert len(graphs(9))==650
    total=sum((nine(G) for G in graphs(9)),Counter())
    print('At nine crossings',total)
    assert total==Counter(patterns=2374, same2=18, triangle=2, same3=1, one=1)
