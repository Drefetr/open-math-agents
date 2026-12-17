from leaflink import embeds
import sys
for line in sys.stdin:
    e,cap,*r=map(int,line.split())
    a=[{j for j in range(12) if m>>j&1} for m in r]
    print(*r)
    for x,h in enumerate(a):
        for n in range(8,11):
            if n-len(h) not in (2,3):continue
            groups=set()
            for b,C,p in embeds(a,x,n):
                if max(map(len,b))>5 or not any(b[i]&C for i in C):continue
                # Ordered by contact degrees then by their masks.
                groups.add(tuple(sorted((len(b[i]&C),sum(1<<j for j in h if p[j] in b[i])) for i in C)))
            for g in sorted(groups):
                print(x,n-8,*(d*4096+m for d,m in g))
    print(-1,flush=True)
