from proof import *
def run(t,F,path):
    a=graph(t)
    w=[max(0,len(h)-6) for h in a]
    if max(w)>2:return
    w=bound(a,[[f] for f in F],w)
    if max(w)>2 or not viable(a,w):return
    cuts=read(path/str(t))
    while max(w)<=2 and viable(a,w):
        v=bound(a,cuts,w)
        if v==w:
            if not cuts or exact(a,cuts,10)[0]:print(t,*w,flush=True)
            return
        w=v
if __name__=='__main__':
    for l in open(sys.argv[1]).readlines()[int(sys.argv[3])::6]:
        t,_,*F=map(int,l.split())
        run(t,F,Path(sys.argv[2]))
