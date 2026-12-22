"""Check the local crossing rank prices on all small nonbipartite links."""
from itertools import combinations


def links(h):
    # A shortest odd cycle is induced. For h<=7 it has 5 or 7 positions.
    for c in range(5,h+1,2):
        free = [(u,v) for u,v in combinations(range(h),2) if v>=c]
        for mask in range(1<<len(free)):
            adj = [{(j-1)%c,(j+1)%c} if j<c else set() for j in range(h)]
            for i,(u,v) in enumerate(free):
                if mask>>i & 1:
                    if adj[u]&adj[v]:
                        break
                    adj[u].add(v)
                    adj[v].add(u)
            else:
                if all(adj):
                    yield adj


def dimension(adj, ext, equal):
    # Count free signs. The relation on each connected component is
    # determined by one coordinate or forces that coordinate to zero.
    edges = {v:[(x,-1) for x in adj[v]&ext] for v in ext}
    if equal:
        for v,nbr in enumerate(adj):
            if v not in ext:
                for x,y in combinations(nbr&ext,2):
                    edges[x].append((y,1))
                    edges[y].append((x,1))
    sign = {}
    ans = 0
    for x in ext:
        if x in sign:
            continue
        sign[x] = 1
        todo = [x]
        consistent = True
        while todo:
            v = todo.pop()
            for u,s in edges[v]:
                if u in sign:
                    consistent &= sign[u] == s*sign[v]
                else:
                    sign[u] = s*sign[v]
                    todo.append(u)
        ans += consistent
    return ans


def audit():
    cases = 0
    for h,debt in ((5,5),(6,4),(7,1)):
        peaks = [-1000]*(h+1)
        for adj in links(h):
            for mask in range(1<<h):
                ext = {x for x in range(h) if mask>>x & 1}
                j = len(ext)
                inside = set(range(h))-ext
                twice = sum(len(adj[v]-ext) for v in inside)
                cross = sum(len(adj[v]&ext) for v in inside)
                extra = sum(max(0,len(adj[v]&ext)-1) for v in inside)
                f = dimension(adj,ext,False)
                g = dimension(adj,ext,True)
                phi = twice+3*cross-3*(h-j)-6*f
                score = 7*phi+3*(-3*extra+6*(f-g))
                peaks[j] = max(peaks[j],score)
                assert score <= 9*j-7*debt
                cases += 1
        print('h =',h,'maxima',peaks)
    print('checked',cases,'small-link placements')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    audit()
