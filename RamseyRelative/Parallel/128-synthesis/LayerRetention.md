# Returning an independent part of a safe layer and keeping the rest

The half-size example of [SimultaneousRoutes §3](SimultaneousRoutes.md)
uses only triangles with **two** layer vertices. Such triangles cannot
carry the obstruction alone at first failure. Every safe layer of
size $m$ then has a packing of at least
$(m-\rho(m)+1)/4$ disjoint forbidden cliques with **exactly one**
layer vertex, where $\rho$ is the inverse triangle-free Ramsey order.
There is a stronger version with extra support conditions.

The order saving comes from keeping one site for every unreturned
layer point. Clearing the exterior first allows even a nonbipartite
original link. Only the tips of active internal edges need to be
assigned to these sites.

## 1. A joint construction

Use one four-clique-free graph $G$ of order $n$, safe rank $C$.
Safety excludes bare edges and triangles. Write $M(j)$ for maximum
triangle-free order at independence at most $j$, $M(0)=0$,
$\rho(m)=\min\{j:M(j)\ge m\}$ and
$\Delta_d(C)=M(C)-M(C-d)$. Fix a safe layer $S$ of size $m>0$.
Make an arbitrary preliminary vertex deletion $Z$, costing $z$,
leaving $P=S-Z$ and $V=V(G)-(S\cup Z)$.

Require no **original** bare edge between $P$ and $V$. In $G[V]$
protect every edge with a tip in $P$. Use any four-clique-free
graph $H$ on $V$ in which every intrinsic safe set is originally
safe and avoids simultaneous selection of the ends of any protected
edge. In particular one may use [TargetRows §2](TargetRows.md)
when its terminal triangles contain no protected edge. The procedure
runs entirely inside $V$. It keeps protected edges until bare,
never removes a bare edge, and every lost ordinary triangle leaves
a bare pair. Other triangles lost through this procedure contain
a protected edge. These facts give the required property even if
the preliminary deletion destroyed old supports.

Put $F$ on $P$ with edge $ij$ whenever some $x\in V$ makes
an original triangle $ijx$. It is triangle-free since $S$ is safe.
Choose an independent set $I$ of $F$ of size $d>0$. Assign each
such triangle to at least one of $i,j$ outside $I$. For each
$j\in P-I$ require its row of assigned tips to be independent in
$H$. This is a two-literal test for fixed $I$. Use a bit per
incident slot and tip, require at least one endpoint bit for
each triangle, forbid pairs of adjacent tips at the same slot,
and set bits at $I$ false.

**Theorem.** There is a four-clique-free output of rank at most
$C-d$ and order at least
$$
                 n-z-d+|D|,\qquad D=P-N_F[I].                    \tag{1}
$$
For the bonus $|D|$ require both endpoints of each edge within
$D$ to take all its tips, and for an edge from $D$ to
$P-(D\cup I)$ require the endpoint outside $D$ to take all
its tips. One may always waive the bonus by using $D=\varnothing$
and the original assignment test. Any subset of $P-N_F[I]$
also works with these extra requirements.

**Proof.** Keep $H$ and give every $j\in P-I$ a primary site
seeing its assigned row. Add one secondary site per $j\in D$,
joined to its primary, and put $F[D]$ on the secondary sites.
There are no other edges. Every new edge is bare by row
independence, the matching and triangle-freeness of $F$.
In particular no old bare edge in $H$ gains support.

A safe output selection projects its sites injectively to $P-I$.
Add $I$ and keep the selected exterior points. No forbidden
clique uses only layer points. The assumptions on $H$ and
bareness handle zero or one layer point. In a triangle $ijx$
with $x$ selected, two selected primaries are impossible by
assignment, as are a returned point and a selected primary.
No secondary represents a neighbour of $I$. Two secondaries
on an edge are forbidden, and a secondary with a primary is
excluded by the required tip at the primary. This proves (1).

In particular if every full row
$$
 A_i=\{x\in V:\text{some } j\in P\text{ makes } ijx
                    \text{ an original triangle}\}
$$
is independent in $H$, any $I$ works with the full bonus.
Relative to [LocalPairs](LocalPairs.md), the essential change
is that the cleared graph certifies all the one-layer conditions
before assigning any two-layer triangle. A whole link need not
admit a two-colouring.

## 2. A packing forced at every least failure

Now assume $n>M(C)$ and smaller-cap comparison. For every
successful construction (1),
$$
 z+d-|D|\ \ge\ n-M(C-d)\ \ge\ \Delta_d(C)+1.                     \tag{2}
$$
In particular a full-row success for $r=|P|>0$ with
$d=\rho(r)$ requires
$$
                   z\ge r-\rho(r)+1,                            \tag{3}
$$
even ignoring the bonus. Indeed $\alpha(F)\ge\rho(r)$ and
$\Delta_d(C)\ge M(d)\ge r$ by disjoint union. The functions
$\rho(r)$ and $r-\rho(r)$ are nondecreasing since $M$ is
strictly increasing. This uses no jump regularity.

Start with all slots and any prescribed exterior veto of size
$y$. Repeat the following steps on the remaining $P,V$.

1. If there is an original bare crossing edge, take it.
2. Otherwise run the protected clearing on the current induced
   exterior. If a protected edge $xy$ lies in a terminal triangle
   $xyt$, take the original triangle $ixy$ for a current tip
   $i\in P$ of $xy$. Optionally reserve $t$ with it.
3. If clearing succeeds but a full row fails, take $ixy$ from
   an edge $xy$ of $H[A_i]$. Both $x,y$ tip internal edges
   $ij,ik$ with $j\ne k$ by four-clique exclusion. Thus the two
   spokes have actual continuations on the layer. The partners
   need not be disjoint between records.
4. Otherwise stop.

Delete the taken vertices and any reserved tip permanently.
Recompute from the original induced graph each time. No persistence
of terminal families under a change of protected edges is assumed.
The cliques have disjoint vertices, with exactly one slot each.
Reserved tips are disjoint from them and from one another.

For $p$ records let $b$ be the bare count and $t$ the number
of additionally reserved tips. Then $r=m-p$ and
$z=y+3p-b+t$. At stopping, (3) gives
$$
            4p-b+t+y\ \ge\ m-\rho(m-p)+1.                        \tag{4}
$$
If all slots are gone this holds directly. With no reservations
and no veto, $p\ge(m-\rho(m)+1)/4$. With every terminal tip
reserved, $p\ge(m-\rho(m)+1)/5$. The two runs can give different
packings. In the second run every triangle record either has
a reserved exterior tip on its opposite edge or has the two
distinct internal continuations described in step 3.
Since $M(j)/j$ tends to infinity by [Ramsey growth](RankLoss.md),
the loss $\rho(m)$ is sublinear.

In fact a maximal packing of arbitrary one-slot conflicts already
gives the unreserved cardinality bound. After removing it there
are no one-slot conflicts left, so full rows work with the
induced exterior. The algorithm gives the extra witness structure.

### One common veto over several layers

For disjoint safe layers $S_i$ of orders $m_i$ take a common
fresh region $V$ outside them. Allow the same layers to repeat.
Run the algorithm in sequence with fresh points consumed globally,
resetting slots for every copy. For a given copy let $u$ be the
number of fresh vertices previously used and
$y_i=n-m_i-|V|$. Its actual initial veto costs $y_i+u$,
including all other layers. If $p_i<m_i$, put $r_i=m_i-p_i$.
With all terminal tips reserved we have the necessary bound
$$
 y_i+u+4p_i\ \ge\
 \max_{1\le j\le\alpha(F_i)}
             (n-M(C-j)-j) .                                     \tag{5}
$$
Here $F_i$ is formed on the final slots of this copy. This is
(2) with arbitrary independent returns and no bonus. For instance
when $S_i$ is independent, all but at most
$\rho(y_i+u+5m_i)$ slots are used, since $M(r_i)$ is at most
$y_i+u+4p_i+r_i$. For a single independent layer of order
$\Theta(C)$ and $o(C/\log C)$ repetitions with no initial veto,
this misses $o(C)$ slots per repetition by the same Ramsey growth.
For general layers (4) can already become vacuous after one
repetition. The repeated two-slot theorem does not by itself
eliminate that loss.

## 3. A separation at a fixed opening

Use $h$ disjoint copies of the following module. The layer is a
path $1,2,3,4,5$ with a private tip on each edge. Join the tips
on $23$ and $34$. At each slot add a private five-cycle entirely
adjacent to it, with no other contacts. These are all the edges.
The graph is four-clique-free and the path is safe. Every slot
has a nonbipartite link, and the full row at 3 contains an edge.

The exterior is triangle-free, so all protected edges are already
bare there. Return $1,3,5$ and assign every path triangle to
its even endpoint. The two rows are independent. The output
therefore retains two sites per module. Requiring every full
row to be independent fails even though the assignment works.

To separate the bills, put $j=3h+1$ and choose $C$ sufficiently
large for this fixed $h$ with $\Delta_j(C)=o(C)$ along a sequence,
by summing fixed-length jumps as in [PairElimination §3](PairElimination.md).
Take $k=\Delta_j(C)-3h-1>0$ using $M(j)\ge2j$.
Add a disjoint $K_{k,k-1}$ and pad with disjoint edges to safe
rank $C$ (module rank is bounded independently of $C$). Delete
the closed neighbourhood of a point on the larger shore,
costing $k$ and dropping rank by one. Apply §1 to the remaining
graph for another $3h$ drop. The common bill is
$$
               k+3h=\Delta_j(C)-1,\qquad
               k+5h=\Delta_j(C)+2h-1
$$
for keeping the even sites and discarding the whole layer
respectively. This is a strict separation at that preparation
and depth. The examples are below first-failure order and have
other cheap openings. They do not prove that every earlier
construction fails.

[Checks](layer_retention.py) verify safe projection and both
packing counts on small graphs, and check the module. The open
question is whether enough of the one-slot records in (4) can
be handled at once to meet (2) in the profitable direction.
