from endpoint44 import *
F=allroot(L[:7],4)
for j,a in enumerate(links(10)):
    t=sum(map(len,a))//2
    if max(map(len,a))>5:continue
    force=[i for i,h in enumerate(a) if len(h)==5 or (len(h)==4 and not obstruction(4,set(families(a,i,4)),F))]
    print(j,t,*force,flush=True)
