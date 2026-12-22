from ninefilter import *
def encode(g):
    k=1
    for row in sorted(g,key=lambda r:(len(r),r)):
        x=1
        for entry in row:x=x*5+entry
        k=k*1024+x
    return k
for g in D[8]|D[9]:print(encode(g)%(1<<64))
with open(sys.argv[1],'w') as out:
    for a in L:
        if max(map(len,a))<=4:
            print(len(a),*(sum(1<<j for j in h) for h in a),file=out)
