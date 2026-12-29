# The restriction to E has unbounded finite cost

**Theorem.** For every integer $k\ge 1$ there is an all-terminal
K₄-free host with an alternating root and one good signing on which
both exteriors are connected. All four outside conditions hold.
For **each of the eight orders**, deleting $xv$ with the original
ordered anchors and free $Y,U,V,W$ gives

$$
\min |T| = 1,\qquad \min_{T\subseteq E}|T| = 2k .
$$

Here $E$ is the actual exterior row of $p$ on the chosen sign.
The same statements hold if the two minima are taken over all eight
orders of this signing. The free direct graph and all nine free site
types of independence three still succeed on each sign, as does
extending the new whole side by one vertex. The theorem
leaves the unrestricted singleton question open.

The proof uses the checked 920-label input as a seed, a computation
on eleven vertices and a paper existence argument. No search over
the resulting large hosts is assumed.

## 1. Two finite facts

Use [inputs/eight.json](inputs/eight.json) and its verified proofs.
All labels are terminal, $p=1$ has only bare contacts, and both
exteriors are connected. On every order the following hold.

* For **every** independent $V$ off the second anchor there is an
  old near missing both the first anchor and $V$, also avoiding
  label 144.
* The six sites other than $t$ already admit the required rows with
  the two anchors fixed, including every independence test on
  those six sites.

The first fact follows from the planted near check in
[check.py](check.py). It can also be seen directly in each verified
`zero` tree. Every split concerns row 4 and every leaf names mask
$81=xvt$ and a trace omitting 144. Follow the choices of $V$.
No branch has fixed a contact at $u,w$, so a leaf excludes every
remaining hit of $V$ by independence, the second anchor or a
preceding membership decision. For the second fact simply discard
site $t$ in a `five` witness.

The local graph $H$ has labels $0,\ldots,10$ and the 21 edges in
[amplify.py](amplify.py). It is triangle-free with three pairwise
disjoint independent sets
$$
 R=\{4,9,10\},\qquad D=\{3,5\},\qquad B=\{2,6\}.
$$
A maximum means a maximum independent set throughout. The following
facts use all $2^{11}$ subsets.

1. There are twelve maxima, each of size four. Each meets $D\cup B$.
2. For every independent $L$ off $R$ and every $e\in B$, some maximum
   misses $L\cup\{e\}$.
3. For each maximum $S$ fix distinct $x\in S-(R\cup D)$ and
   $y\in S-(R\cup B)$.

Run `python3 -B amplify.py`. [Amplify.txt](Amplify.txt) lists the
choices in (3) and checks (2) over all 37 independent projections.
The graph $H$ here has its own local numbering.

## 2. Sparse edges for two uses below

Here is the sampling argument with constants fixed before taking
the size parameter $m$ large. Start with $O(m)$ vertices and a
prescribed triangle-free graph of maximum degree $O(1)$. For each
eligible unordered pair sample independently at probability
$m^{-9/10}$, assigning a uniform tag from a fixed finite list
when requested. Eligible pairs are nonedges with no prescribed
common neighbour. The sampling tags are just directions and indices
used in the construction.

In each use there are constantly many ordered pairs of disjoint
source and destination groups, each of size at most $m$, with
the destination group of size $m$ and all but $O(1)$ destinations
eligible for each source. Require both tests below for a fixed
integer $r\ge 2$ and $0<\delta<1/(2r)$. Each source can specify
its own desired tag for edges to the target group.

* Every $a$ sources, $1\le a\le\delta m$, reach at least $ra$
  distinct destinations with the specified tags.
* Any source and target subsets of sizes at least $\delta m$ have
  a connecting edge with the specified source tag.

For the first test exclude any $ra$ destinations. The remaining
mean is $\Omega(a m^{1/10})$ against $\exp(O(a\log m))$ choices,
including tags and exclusions. For the second the mean is
$\Omega(m^{11/10})$ against $\exp(O(m))$ choices. Binomial lower
tails at half the means and a union bound give all these edge
counts simultaneously with probability tending to one.

Delete every sampled edge on a triangle. The maximum sampled degree
is $O(m^{1/10})$ with high probability by the binomial upper tail.
For a vertex expose its sampled neighbours $A$ and let $F$ denote
its prescribed neighbours. Conditional on this star with
$|A|=O(m^{1/10})$, sampled edges inside $A$ or between $A,F$
have total mean $O(m^{-7/10})$. The probability of at least three
is $O(m^{-21/10})$ by the third factorial moment. Also, the probability
that some sampled star contains two disjoint prescribed edges is
$O(m^3 m^{-36/10})=o(1)$ by counting their four required sampled
incidences. Thus the prescribed edges within each $A$ are bounded
in number, since all meet the endpoints of any one of them and
the prescribed degree is bounded. There can be no triangle with
just one sampled edge. Consequently deletion costs $O(1)$ edges at
each vertex, preserving both tests. This proves simultaneous existence
of a triangle-free choice. All constants may depend on fixed earlier
choices.

## 3. Many alternatives of equal rank

Fix $k$. Make $k$ groups of $m$ copies of $H$. At the level of
**copies**, use §2 with empty prescribed graph and all intergroup
pairs eligible. Take $r=k+1$, $\delta=1/(4r)$ and let each tag
choose one of the two directions and one of the twelve source maxima.
Write an edge as $A\to A'$ with index $S$.

At the vertex level, for this edge join $x$ of (3) in $A$ to both
points of $D$ in $A'$, and $y$ to both points of $B$ in $A'$.
There are no other intercopy edges. A triangle on three copies
is impossible by construction. On two copies it is excluded since
$D,B$ are disjoint independent and the two sources are distinct.
The unions of the respective $R,D,B$ sets, denoted $\mathcal R,
\mathcal D,\mathcal B$, are still disjoint independent sets.
In particular $x$ was chosen outside $D$, $y$ outside $B$,
and no intercopy edge touches $R$.

Call a copy active in an independent selection if all four points
of some maximum $S$ are selected there. Its outgoing edges indexed
by $S$ force their targets inactive by (1). Two groups cannot each
have at least $\delta m$ active copies by the second test. If no
group has that many there are fewer than $m$ active copies.
Otherwise take the unique large group. If the largest other active
count is $a>0$, at least $(k+1)a$ copies in the large group are
inactive by the first test. Hence there are at most
$m-(k+1)a+(k-1)a<m$ active copies. For $k=1$ the bound of $m$
is immediate.

The resulting graph $M$ has rank
$$
 h=3km+m.
$$
Indeed each inactive copy contributes at most three. Equality is
attained by any maxima in one whole group and $R$ everywhere else,
since no intercopy edge touches $R$. Every maximum has one whole
active group. Inactive copies at equality need not be identified.

Two consequences will be used.

* Select a designated copy per group. The union of $D\cup B$ in
  those $k$ copies hits every maximum, because a designated copy in
  the active group is active.
* Given an independent $L$ off $\mathcal R$ and a subset of
  $\mathcal B$ of size less than $2k$, some maximum misses both.
  Choose a group with at most one specified $B$ point. Use (2)
  separately in each copy of this group, choosing an arbitrary
  point to avoid when none was specified. Use $R$ in all other
  groups. These choices are jointly independent even with the
  intercopy edges.

## 4. One component shared by all orders

Number the links $0,1$ and $2,3$ by shore, using local indices in
this section. Write $i^*$ for the mate of $i$. For each ordered
opposite pair $i,j$ take a disjoint copy $M_{ij}$ of $M$. Give each
$i$ an independent pool $X_i$ of $n$ points with one reserved point
$w_i$. First fix $M$ and then take $n$ sufficiently large. Define
the link and bare-neighbour contact sets by
$$
 P_i=X_i\ \cup\!
 \bigcup_{j\ {\rm opposite}\ i}
       (\mathcal R_{ij}\cup\mathcal D_{ji}),
 \qquad
 E_*=\bigcup_{i,j}\mathcal B_{ij}.
$$
These five sets are pairwise disjoint. Protect the four sets
$$
 U_i=X_i\ \cup\!
 \bigcup_{j\ {\rm opposite}\ i}(V(M_{ij})\cup\mathcal D_{ji})
$$
from any new internal edge. In particular $P_i\subseteq U_i$.
Use §2 with size $n$, $r=5$ and $\delta=1/20$. Sample only pairs
with at least one pool endpoint, sharing no protected set. Forbid
pairs of reserved points and edges from reserved points to modules.
The prescribed graph consists of the fixed modules and the isolated
pools. For destination $X_i$ take four source groups, the three other
pools separately and the union of all module points outside $U_i$.
All but at most one destination per source are eligible since $X_i$
occurs only in $U_i$. No tags are needed. Thus the resulting
triangle-free graph $Q$ preserves the independence of all five
contact sets.

Each $U_i$ has capacity
$$
 q=n+2h+4km
$$
from its pool, two outgoing modules and two incoming independent
$\mathcal D$ sets of size $2km$ each. All contributions can
be full simultaneously. In any independent selection of size at
least $q$, exactly one pool $X_i$ contributes at least $\delta n$
by the second test and the constant total size of the modules.
Suppose $a$ selected points lie outside $U_i$. In each of the
four source groups the selected points number less than $\delta n$.
The largest such group forces at least $5a/4$ omissions from $X_i$
by the first test. Hence $a=0$, since otherwise the selection
has size at most $q+a-5a/4<q$. This proves $\alpha(Q)=q$
and every maximum fills a whole pool and attains both outgoing
module bounds.

The graph $Q$ is connected. Every module vertex lies outside at
least two protected sets, so has a pool neighbour. A component with
a pool vertex has more than $\delta n$ points in some pool,
since otherwise expansion from its largest pool into another one
contradicts maximality of that count. It has all but fewer than
$\delta n$ points of each other pool by the second test. Two such
components cannot be disjoint.

Here are three properties of $Q$.

1. Every maximum meets $P_a\cup P_b\cup E_*$ for every opposite
   pair $a,b$. For a maximum in $U_i$, if $i$ is one of the two
   indices this follows from $X_i$. Otherwise one index $j$ is
   opposite $i$. The full module $M_{ij}$ pays by
   $\mathcal D_{ij}\cup\mathcal B_{ij}$ in §3.
2. Given an independent $L$ off $P_i$ and $K\subseteq E_*$ of size
   less than $2k$, some maximum in $U_i$ avoids $L,K,P_{i^*}$.
   All pool and incoming $\mathcal D$ points there belong to $P_i$,
   and $U_i$ misses $P_{i^*}$. Use the avoidance construction of §3
   on each outgoing module, where $L$ avoids its $\mathcal R$.
3. For each $i$ there exist independent $L$ off $P_i$ and
   independent $K$ jointly hitting every maximum. For $|K|=1$
   take $K=\{w_i\}$, $L=\{w_a:a\ne i\}$. For $K\subseteq E_*$
   of size $2k$ keep these three points of $L$, choose one
   outgoing module $M_{ij}$ and take $D$ into $L$ and $B$ into
   $K$ in one designated copy per group there. These choices work
   by §3 and the reserved-point exclusions.

## 5. Attach the component

Take the seed with cap $C=221$. Remove all exterior edges of $p$,
keep $rp$, and adjoin $Q$. Join link $i$ to $P_i$ and $p$ to
$E_*$. Add a single bridge from old label 144 to local label 0
in one copy of $H$ in $M_{02}$. This endpoint is in none of the
five contact sets, and neither choice in §4(3) uses it. There
are no other changes. The bridge makes both exteriors connected.

Every new edge is bare by triangle-freeness and the independence
and disjointness checks. In particular the bridge cannot have a
boundary common neighbour. No old triangle was removed. Thus the
old markings on remaining edges and the signing survive, with the
same alternating root and no K₄. The new row of $p$ is $E=E_*$
on both signs.

The new safe cap is at most $C+q$. An old part of an ambient-safe
selection larger than $C$ must have size $C+1$, use $p$ and omit
the root. If its links lie on one shore, replace $p$ by the root in
the original graph. This makes no triangle or bare conflict,
contradicting the old cap. Thus two opposite links occur, and
§4(1) bounds the selection from $Q$ by $q-1$. In all other
cases the bound is immediate.

On either sign, every new top consists of an old top and a maximum
in $Q$ compatible across the bridge. Such pairs exist, for example
by taking a maximum in $U_1$, which omits the bridge endpoint.
The root and such a top attain the claimed cap. The old bipartite
outside transversals still work. To exclude an independent outside
transversal, take an old top missing its old part. Apply §4(2)
with $K$ empty and $i$ a link of the indicated shore other than 0.
This supplies a maximum missing its new part and avoiding the
bridge endpoint, which occurs only in $U_0$. The union is a missed
top. All these arguments use a single sign at a time.

Fix the second anchor at $i$ and first at $i^*$. Suppose
$T\subseteq E$ with $|T|<2k$. Since $zv$ remains, $V$ misses
the second anchor. Take a near from §1 missing its old part, the
old first anchor and 144. By §4(2) a maximum in $U_i$ misses
the new part of $V$, all of $T$ and the new first anchor contacts.
The union is a new near since the bridge is avoided. This violates
$xvt$, regardless of $Y,U,W$. In particular $T$ cannot be empty.

For the upper bounds retain the six old rows from §1, enlarge
the anchors by their prescribed contacts, add $L$ of §4(3) to
$V$ and put $T=K$. The fresh contacts at $v$ avoid $P_i$ and
the other free rows $Y,U,W$ were left on old labels, so all
row constraints hold. The bridge endpoint in $Q$ is unused.
Any independent set avoiding $t$ is within the new cap by the
six-site bound and $\alpha(Q)=q$. The singleton $t$ is automatic. The
pairs $xt,zt$ and triple $xzt$ pass by the original anchor
guarantees. The pair $vt$ passes by §4(3). A near at $xvt$
either has an old top, hit by $x$, or has a maximum in $Q$,
hit by $v,t$. These exhaust the tests and prove both stated
minima. The free direct and free independence-three witnesses
carry over unchanged, since those rows have no anchor restrictions
and the extra exterior contributes at most $q$. The same holds for
the repeated-anchor witnesses upon adding the prescribed new contacts
to the three anchor rows. Finally the old row $U$ of the explicit
singleton solution in the README lies in the old exterior and hits
all three old ranks. The six boundary labels still admit a perfect
matching on each sign. A whole-side independent set of size $C+q$
uses at most three boundary labels and at most $q$ labels of $Q$.
Its old exterior part therefore hits $U$. Adding a vertex with
precisely this independent neighbourhood extends the induced side.

The new order is $920+88km+4n$ and the exact cap is $221+n+10km+2m$.
The construction uses one signing for each $k$. It gives no
lower bound over alternative signings or all live routes.
