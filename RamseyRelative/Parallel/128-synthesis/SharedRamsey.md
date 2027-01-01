# Wiring the common part of the rows

A common part of many independent rows can itself carry a Ramsey
graph. The new sites need only see the private parts. This gives
a test using actual common neighbours in the original opening,
even when every pair of the original rows intersects.

The gain over keeping all old edges fixed can be an **unbounded
factor** on one contact domain. In Section 4 the comparison also
allows arbitrary preliminary deletions within that domain. This
restriction matters.

## 1. Two Ramsey graphs on one opening

Use a four-clique-free graph $K$ of intrinsic safe rank at most $c$,
where safety excludes triangles and bare edges. Put
$$
 f(U)=c-\max\{|T|:T\text{ safe in }K,\ T\cap U=\varnothing\}.
$$
Do not remove tips when evaluating this function. Let $X$ be
independent and take pairwise disjoint independent sets $P_i$
outside $N_K[X]$. Empty private sets may repeat. Edges between private sets are allowed. Put
$a_i=f(X\cup P_i)$.

Place a triangle-free graph $R$ on **old** vertices $X$, with
$\alpha(R)\le q$. Let $Y$ hit all triples
$$
           \{x,x',z\},\qquad xx'\in E(R),\quad
                   z\in N_K(x)\cap N_K(x').                     \tag{1}
$$
Delete $Y$ and install the surviving edges of $R$.
On the indices take another triangle-free graph $Q$. Give index
$i$ an independent group of $w_i$ new sites, complete across
edges of $Q$, each seeing exactly $P_i-Y$ in the old graph.

**Order theorem.** If for every nonempty independent index set $S$
of positive-weight indices,
$$
        q+\sum_{i\in S} w_i\ \le\
             f\left(X\cup\bigcup_{i\in S}P_i\right),              \tag{2}
$$
the cap is at most $c$ at net gain $\sum w_i-|Y|$ over $K$.

One new edge within $X$ cannot form a triangle with two old edges
by (1). Two such additions cannot use an old edge since $X$ was
independent. The new sites have independent rows disjoint across
template edges and miss $X$. Thus all new edges are bare, there
is no four-clique, and the old part of a safe selection was safe
in $K$. If no site occurs this suffices. Otherwise remove the at
most $q$ selected points of $X$ from that old part. The remainder
avoids the entire union in (2), paying for them and all selected
sites. In particular a point of $Y$ is paid for only once even if
it supported many proposed edges.

Write $M(j)$ for the triangle-free order at independence cap $j$.
Suppose $|X|\le M(q)$, $p=M(b)$ private sets are available with
$a_i\ge a$, and $a\ge q+b$, $b\ge1$. Restrict a Ramsey extremizer
to $X$ and use a second extremizer on the indices, with
$w_i=\lfloor(a-q)/b\rfloor$. The guaranteed gain is
$$
                  M(b)\lfloor(a-q)/b\rfloor-|Y| .                \tag{3}
$$
This **constructs** the template from row prices without requiring
that any two of the high-price rows be disjoint. There is no charge
of $|X|$ in (3).

## 2. What a first failure must pay

At the least failing cap $C$ take a maximum-order graph $G$,
minimizing marks. Use any of the following budgets $h$ on net gain.

* For $K=G-D$ at $c=C$ use $h=|D|$, or $|D|-1$ when $D$ meets
  a marked edge. The construction creates no marks.
* For any opening already at $c<C$ use $h=M(c)-|K|$ by smaller-cap
  comparison. This includes the joined graphs of
  [EnforcementPrice](EnforcementPrice.md).

For any fixed placement with total site count $m>h$, (1) must
have transversal number at least $m-h$. It contains at least
$\lceil(m-h)/3\rceil$ vertex-disjoint triples, since the union
of a maximal packing hits every triple. This is true for **every**
placement of $R$ on $X$.

There is a placement-free price. Put $s=|X|$, $N=M(q)\ge s$,
and for $z\notin X$ set $d_z=|N_K(z)\cap X|$. For $N\ge2$ let
$$
       B(X,q)=\sum_{z\notin X}
          \min\{1,\tbinom{d_z}{2}q/(N-1)\}.
$$
For smaller $N$ set $B=0$. A random injection into the Ramsey
graph places any pair on an edge with probability at most
$q/(N-1)$ since neighbourhoods are independent. Delete $z$
once if it tips any installed edge. The expected cost is at most
$B$. Consequently under the row hypotheses of (3),
$$
       M(b)\lfloor(a-q)/b\rfloor\ \le\ h+\min(s,B(X,q)).           \tag{4}
$$
Deleting all $X$ explains the $s$ alternative.

In particular if the numerical inequality fails, $f(X)<a$ by
applying (4) to empty private sets. Take a maximal
disjoint family of private extensions with price at least $a$.
Its union has size at most $(M(b)-1)c$ since each row is independent.
Outside this union and $N_K[X]$, **every independent set** $P$
admits a safe selection of size at least $c-a+1$ missing $X\cup P$.
Otherwise it would extend the family. This localizes the alternative
to a common exceptional region, with all avoidances tested in $K$.

## 3. Two rows can use adjacent roots

For just two rows $I,J$ take $X=I\cap J$ and the two private
differences. Write $a=f(I)$, $b=f(J)$. Suppose $q\ge1$,
$|X|+2\le M(q)$ and $a,b\ge q$. Choose adjacent roots $u,v$ of
a triangle-free extremizer of cap $q$ and inject $X$ into its
other vertices, discarding unused vertices. Use (1) on the induced wiring of $X$.

Replace the roots by independent groups of sizes $a-q+1,b-q+1$,
retaining the complete crossing and all their template contacts
into surviving $X$. Each group also sees its surviving private
difference. The extra contacts are bare since the differences
are independent, disjoint and anticomplete to $X$. Template
contacts are bare by (1), triangle-freeness and the same separation.
If a selection uses the first group, it misses the second and takes
at most $q-1$ old points of $X$, by projecting one site to $u$.
Removing those old points clears $I$ and pays for the group.
The reverse direction uses $v$. Thus
$$
                        a+b-2q+2\le h+|Y| .                       \tag{5}
$$
This saves two sites of capacity over using a separate wiring of
independence $q$ and a single template edge. For a random injection
off the roots the bound in Section 2 holds with $N=M(q)-2$ in
the denominator convention. In particular if no pair in $X$ has
a common neighbour, a surplus $a+b-h\ge2q-1$ forces
$|X|\ge M(q)-1$. This is a Ramsey-scale alternative to the
[linear overlap bound](ReservedSites.md), with an explicit physical
price when common neighbours are present.

## 4. An unbounded separation even after domain deletions

Choose $b\ge1$, $p=M(b)$, then $q$ arbitrarily large with
$M(q)\ge 2(p+1)q$ and $q\ge 2b$. Put $a=2q$.
Take an independent domain
$$
       D=X\sqcup P_1\sqcup\cdots\sqcup P_p,\qquad
       |X|=(p+1)a,\qquad |P_i|=M(a)+2a .
$$
There is a triangle-free host where no two points of $D$ have
a common neighbour and the exact deficit for trace $S\subseteq D$ is
$$
       d(S)=\max\{0,\ a-|S\cap X|-\min_i |S\cap P_i|\}.           \tag{6}
$$
Here the largest selection with trace exactly $S$ has size $c-d(S)$.
Hence $f(X\cup P_i)=a$ and $f(X)=0$.

**Realization.** Use the [contact table](ContactTables.md) with
the subdivided paths of [TraceJoins](TraceJoins.md). In detail,
$F(S)=|D|-|S|-d(S)$ is nonnegative and decreasing under inclusion:
adding one point lowers the deficit by at most one, and $F(D)=0$.
At each positive level $j\le F(\varnothing)$ use as options the
maximal members $A$ with $F(A)\ge j$. At the leaves of a full
binary tree place these options. Each branching node contributes
a disjoint switch edge whose ends see all options in the respective
child subtrees. There are no other tree edges. For each option
and each $x\in D-A$, put a length-three path between them with
two private internal vertices. No other edges are installed.

The graph is triangle-free and domain neighbours are private.
Let $J$ count all switch edges and all paths. At trace $S$ one
can always obtain $J$ outside points by omitting the options.
Each path contributes one interior point unless both terminals
are selected. Selecting $t>0$ options in a level forfeits both
ends of exactly $t-1$ switch edges, counting the branching nodes
of the selected leaves. The level therefore adds one precisely
if a single option containing $S$ is available. This gives (6)
with $c=J+|D|$. Importantly after any deletion inside $D$, each
surviving trace has exactly its former optimum. The same path
calculation works, or simply retain an old optimizer of that trace.

**The comparison.** Allow arbitrary deletions $Y\subseteq D$,
then an arbitrary triangle-free template with independent rows
inside $D-Y$ disjoint across its edges. Keep the old induced graph
unchanged. Every successful installation at cap $c$ has net gain
at most $a$.

Indeed the empty trace forces template independence at most $a$,
bounding its order by $M(a)$. Thus assume $|Y|<M(a)$. Each
surviving private part has at least $2a$ points. Every site row
must meet every surviving maximum trace. In particular it must
miss fewer than $a$ points of some surviving private part, since
otherwise we could select $a$ missed points in **each** part
and no common points. Assign this index to the site. Two sites
of the same index share a contact and cannot be adjacent. The
template is $p$-colourable, so has order at most $pa$.

If at least $2a-1$ common points survive, every $a$ of them
form a maximum trace. Each row must then contain all but at most
$a-1$ of the surviving common points. All rows intersect pairwise,
so the order is at most $a$. Otherwise at least
$(p-1)a+2$ points were deleted, leaving net gain below $a$ even
using $pa$ sites. The upper bound is attained by $a$ independent
sites seeing $X\cup P_1$ with no deletion.

**Rewiring.** Equation (3) gives $p\lfloor q/b\rfloor$ additional
sites with no deletion, since $|X|\le M(q)$ and (1) is empty.
The ratio to the optimum above is at least $M(b)/(4b)$.

For completeness $M(b)/b$ is unbounded by an elementary alteration.
On $n$ vertices take edges independently with probability
$n^{-2/3}$. Expected triangles are at most $n/6$, while for
$k=\lceil 4n^{2/3}\log n\rceil$ the expected number of independent
$k$-sets is at most $n^k\exp(-n^{-2/3}\binom{k}{2})=o(1)$.
Thus some graph has fewer than $n/2$ triangles and no such set.
Delete a vertex per triangle to get $M(k-1)\ge n/2$. This also
justifies choosing $q$ above.

The separation concerns the stated contact domain. Other vertices
of the realization are not protected against different openings.
There is no claim of maximum order for these controls. In an
actual first failure the unresolved issue is to find enough private
extensions and a cheap placement simultaneously.

[Checks](shared_ramsey.py) recompute installed ranks, test the
two-root saving with actual tips and check the factored table.
