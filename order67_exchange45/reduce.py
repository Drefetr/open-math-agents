from itertools import product
from collections import Counter

def graph(t):
    a=[set() for _ in range(11)]
    for j in range(11):
        for i in range(j):
            if t>>(j*(j-1)//2+i)&1:
                a[i].add(j)
                a[j].add(i)
    return a

def rows(filename='bounds.txt'):
    for line in open(filename):
        t,*d=map(int,line.split())
        a=graph(t)
        if sum(d)>108 or max(d)>10:continue
        for w in product(*(range(x-8,3) for x in d)):
            r=sum(w)
            if r>20:continue
            h=[i for i in range(11) if w[i]==2]
            s0=max([sum(w[j] for j in a[i]) for i in h]+[0])
            for B in range(8,23,2):
                s=B-r-2
                link=t.bit_count()-8-B//2+s
                if not 10<=link<=20 or not 0<=s<=9:continue
                for f in range(len(h)+1,len(h)+2+s//2):
                    b=B-2*f
                    k=f-len(h)-1
                    if b<w.count(1) or b-w.count(1)+k>10:continue
                    if any(sum(w[j] for j in a[i])+max(0,s-len(a[i])-min(k,len(a[i])))>9 for i in h):continue
                    yield t,a,w,h,B,s,f,s0
if __name__=='__main__':
    c=Counter();m=Counter()
    for t,a,w,h,B,s,f,s0 in rows():
        c[t]+=1
        if s>=s0:m[t]+=1
    print("All pivots",len(c),"Maximising pivots",len(m))
    for code,count in sorted(m.items()):print(code,count)
    assert len(c)==15 and len(m)==6

def check_catalogue():
    from pathlib import Path
    lines=Path('../order67_exclude45/links10.g6').read_text().splitlines()
    assert len(lines)==12172
    counts=[]
    for line in lines:
        assert line[0]=='I'
        bits=''.join(format(ord(c)-63,'06b') for c in line[1:])
        a=graph(int(bits[:45][::-1],2))[:10]
        assert not any(a[i]&a[j] for i in range(10) for j in a[i])
        if min(map(len,a))<2:continue
        edges=[(i,j) for i in range(10) for j in a[i] if j<i]
        if all(sum(((m>>i)^(m>>j))&1 for i,j in edges)<=len(edges)-2 for m in range(512)):
            counts.append(len(edges))
    assert (min(counts),max(counts))==(10,20)
    print('Admissible ten-vertex links',len(counts))

if __name__=='__main__':
    check_catalogue()
