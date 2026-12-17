from denseRoot import build
for tag,F in enumerate(build()):
    for k,d,(u,z) in sorted(F):
        print(tag,k,d,u,len(z),*z)
