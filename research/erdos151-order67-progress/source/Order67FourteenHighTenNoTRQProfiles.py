from collections import Counter
from itertools import combinations_with_replacement

D, X, F=(9,4),(8,5),(7,6)

def types():
    for b in range(6,10):
        for c in range(7):
            if (b,c)==(8,6) or (b==9 and c>=5) or b==c:
                continue
            h=b-c
            if b==9: options=((5,c-1),)
            elif (b,c)==X: options=((3,5),)
            elif b==8 and c>=3: options=((3,c+2),)
            elif b==8: options=((0,c+5),)
            elif (b,c)==F: options=((1,6),(3,7),(4,8))
            elif (b,c)==(7,5): options=((1,7),)
            elif (b,c)==(7,4): options=((1,9),)
            elif (b,c)==(7,3): options=((0,7),(1,8))
            elif b==6 and c>=5: options=((0,c+5),)
            else: options=((0,13-h),)
            for cost,low in options:
                yield (b,c,cost,low)

allowed=list(types())
result=[]
for row in combinations_with_replacement(allowed,5):
    B=sum(x[0] for x in row)
    d=sum(6-x[1] for x in row)
    cross=sum(x[0]-x[1]-1 for x in row)
    E=max(0,cross-16)
    s=max(0,16-cross)
    if (B-E<39 or sum(x[2] for x in row)+E>12 or
        sum(x[3] for x in row)<32 or d+s>12):
        continue
    result.append(row)
print('Total',len(result), 'by grades',Counter(tuple(sorted(x[0] for x in row)) for row in result))
for row in result:
    print(row)
