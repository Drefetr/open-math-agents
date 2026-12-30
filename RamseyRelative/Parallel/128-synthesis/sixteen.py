"""Cap-independent necessary conditions on the eight link endpoints."""
from itertools import combinations
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
import fifteen as t
import fourteen as f
C2='01 02 04 13 16 23 25 37 45 47 56 67'
C3='01 02 04 13 16 23 27 35 45 47 56 67'
graphs=dict(C2=C2,C3=C3,L=f.L,M=f.M,A=f.A,B=f.B)
V=t.V

class Check:
 def __init__(self,name,solver='cadical195'):
    G=graphs[name]
    t.setup(G)
    self.s=Solver(name=solver)
    self.pool=IDPool()
    self.var=self.pool.id
    self.add=self.s.add_clause
    self.limit=k=24-2*len(t.edges)
    self.name=name
    self.parts=[[],[],[]]
    self.extras={}
    self.joinpairs={}
    for i in f.I:
        for j in f.I-{i}:
            u,v=f.I-{i,j}
            self.joinpairs[i,j]=[set((a,b)) for a in f.pairs[u] for b in f.pairs[v] if b not in t.neighbours[a]]
    self.N=t.neighbours
    self.keys={}
    self.defs={a:[] for a in V}
    self.arrow={}
    for a in V:
        for j in range(1,k+1):
            z=self.var(('def',a,j))
            self.defs[a].append(z)
            self.parts[0].append(z)
            if j>1:self.add([-z,self.defs[a][-2]])
    if name=="B":
        for a in "0247":self.add([-self.defs[a][0]])
    for size in range(2,k+3):
        for p in t.strings(size):
            for i in t.owners(p)+([-1] if size<=k else []):
                if name=="B":
                    j=len(set(p)&set("0247"))
                    if i<0 or (size>2 and not (j==2 or (j==1 and size<=4))):continue
                cost=size if i<0 else size-2
                self.keys[p,i]=z=self.var((p,i))
                if cost:
                    part=self.parts[1 if i<0 else 2]
                    prev=None
                    for n in range(1,k//cost+1):
                        present=z if n==1 else self.var(("extra",p,i,n))
                        if n==2:self.extras[p,i]=present
                        if prev:self.add([-present,prev])
                        prev=present
                        for j in range(cost):
                            copy=self.var(("cost",p,i,j,n))
                            self.add([-present,copy])
                            part.append(copy)
    self.atmost(sum(self.parts,[]),k)
    for p in f.pairs:
        self.add(self.cover(p))
    for a,b in t.moves:
        self.test(a,b)
    for a in V:
        for T in self.batches(a):
            bad=[z for (p,i),z in self.keys.items() if a in p and any(e<=set(T)&set(p) for e in t.edges)]
            self.add([-self.arrow[a,b] for b in T]+bad+self.defs[a][len(T)-2:len(T)-1])
    if name=='A':
        for p in ['03','12']:
            for a in p:self.add(self.cover(p)+self.defs[a][:1])
            for (q,i),z in self.keys.items():
                if not set(p)<=set(q):continue
                if i<0 and not any(set(q)&self.N[a] for a in p):continue
                escape=[-z]+[self.defs[a][0] for a in p]+[u for u in self.cover(p) if u!=z]
                if (q,i) in self.extras:escape.append(self.extras[q,i])
                if any(e<=set(q) for e in t.edges):self.add(escape)
                else:
                    for a,b in (p,p[::-1]):self.add(escape+[self.arrow[a,b]])

 def cover(self,p):
    return [z for (q,i),z in self.keys.items() if set(p)<=set(q)]
 def batches(self,a):
    options=[b for b in V if (a,b) in self.arrow]
    for n in range(2,len(options)+1):yield from combinations(options,n)
 def atmost(self,X,k):
    if len(X)>k:self.s.append_formula(CardEnc.atmost(X,k,vpool=self.pool).clauses)
 def test(self,a,b):
    S={q:z for q,z in self.keys.items() if a in q[0] and b in q[0]}
    internal=[z for (p,i),z in S.items() if self.N[a]&self.N[b]&set(p)]
    self.arrow[a,b]=y=self.var(('arrow',a,b))
    self.add([y]+internal+[z for (p,i),z in S.items() if i!=int(b)//2])
    for w,z in self.keys.items():
        if b not in w[0] or w[1]<0:continue
        fail=[l for q,l in S.items() if not any(not pair.intersection(w[0]+q[0]) for pair in self.joinpairs.get((w[1],q[1]),[]))]
        if len(fail)<len(S):self.add([y,-z]+internal+fail)
    for q,z in S.items():
        if z in internal or not (set(q[0])&self.N[b]):continue
        if len(q[0])==2 and q[1]>=0:continue
        self.add([y,-z]+[l for l in S.values() if l!=z]+([self.extras[q]] if q in self.extras else []))

 def budgets(self):
    from pysat.card import ITotalizer
    bounds=[]
    for part in self.parts:
        if not part:bounds.append([]);continue
        with ITotalizer(lits=part,ubound=self.limit,top_id=self.pool.top) as tot:
            self.s.append_formula(tot.cnf.clauses)
            self.pool.occupy(self.pool.top+1,tot.top_id)
            self.pool.top=tot.top_id
            bounds.append(tot.rhs[:])
    for g in range(self.limit+1):
        for b in range(self.limit-g+1):
            h=self.limit-g-b
            ass=[-r[v] for r,v in zip(bounds,(g,b,h)) if len(r)>v]
            if self.name=="B" and b:continue
            if self.s.solve(ass):yield g,b,h

 def patterns(self):
    while self.s.solve():
        model=set(self.s.get_model())
        pat=[a+b for (a,b),z in self.arrow.items() if z in model]
        fixed=[z if z in model else -z for z in self.arrow.values()]
        must=[p+str(i) for (p,i),z in self.keys.items() if not self.s.solve(fixed+[-z])]
        never=[p+str(i) for (p,i),z in self.keys.items() if not self.s.solve(fixed+[z])]
        for p in t.strings(2):
            rows=[int(x[-1]) for x in must if x[:2]==p]
            if len(rows)==2:assert t.joined((p,rows[0]),(p,rows[1]))
        yield pat,must,never
        self.add([-z for z in fixed])

 def outside_only(self):
    # Force no endpoint deficit or extra contact inside U.
    off=[-z for part in (self.parts[0],self.parts[2]) for z in part]
    result=[]
    for (p,i),z in self.keys.items():
        if i<0 and self.s.solve(off+[z]):
            dirs=[a+b for (a,b),v in self.arrow.items() if self.s.solve(off+[z,v])]
            if any(self.s.solve(off+[z,v]) for (q,j),v in self.keys.items() if q==p and j>=0):
                raise AssertionError("possible ordinary co-witness")
            result.append((p,dirs))
    return result

 def deficits_only(self):
    # Forbid every contact costing a positive unit.
    from itertools import combinations_with_replacement
    for z in self.parts[1]+self.parts[2]:self.add([-z])
    for d in combinations_with_replacement(V,self.limit):
        if self.s.solve([z if j<d.count(a) else -z for a,D in self.defs.items()
                         for j,z in enumerate(D)]):
            yield ''.join(d)

if __name__=='__main__':
 import sys
 for name in sys.argv[1:] or graphs:
    import os
    c=Check(name,os.getenv('LINK_SOLVER','cadical195'))
    if not c.limit:
        for pat,must,never in c.patterns():
            print(name,' '.join(pat),'required',*must,'excluded',*never)
    else:
        print(name,list(c.budgets()),'outside',c.outside_only(),'deficits alone',list(c.deficits_only()),flush=True)
    c.s.delete()
