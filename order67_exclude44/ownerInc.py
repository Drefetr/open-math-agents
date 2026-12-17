from denseRoot import L,links,code
T=set()
for a in L+list(links(10)):
    if max(map(len,a))>5:continue
    for i,h in enumerate(a):
        M=set(range(len(a)))-h-{i}
        for j in M:
            u,z=code(a,M,j)
            T.add((len(a)-8,len(a[j]&h),len(z),u,*z))
for row in sorted(T):print(*row)
