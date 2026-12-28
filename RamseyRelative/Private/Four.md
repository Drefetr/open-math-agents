# Adding four vertices around a low-degree vertex

**Theorem.** Let $T$ be a finite triangle-free graph with
$\alpha(T)\le b$, where $b\ge3$. If $T$ has a vertex of degree at
most six, then one can add four vertices at independence cap $b+1$
while leaving $T$ **induced**. The four new vertices can form a cycle.

This is an abstract graph result. Applied to any three-site
extension of $J$ at cap $b$, it gives seven sites over the original
exterior. It does not assert that three such sites always exist.

## 1. A local condition at every three spokes

Suppose no such four-cycle construction works. We will use the
following necessary conditions.

* $\alpha(T)=b$, since otherwise a disjoint four-cycle works.
* Every two vertices have distance at most two. For a more
  distant pair, the two closed neighbourhoods are disjoint
  bipartite transversals of the maxima. Use their two parts
  on opposite vertices of the new cycle as in [Pivot §1](Pivot.md#1-the-private-top-lemma).
* Every edge $ij$ is critical for the cap. If deleting $ij$
  leaves cap $b$, the same two closed neighbourhoods at $i,j$
  in the deleted graph are disjoint and hit all original maxima,
  which are still maximal after deletion. Each splits as the
  singleton and the open neighbourhood, independent even in
  $T$. The four-cycle can be attached directly to $T$.

Here is the additional condition. For **any** three distinct
neighbours $x,z,q$ of a vertex $y$,
$$
      (N_T(x)\cap N_T(z))-N_T(q)\ne\varnothing.                 \tag{1}
$$
Take $P=V(T)-\{x,y,z\}$ and the three exterior rows $A,L,A'$
of $x,y,z$, respectively. Triangle-freeness gives the path,
independence of the rows, and $L$ disjoint from the other two.
Adjoining a site shows each row hits every independent $b$-set
in $T[P]$. Adjoining the two ends gives the near condition on
$A\cup A'$. Use $q\in L$ and $B=A'-A$ in the private-top lemma.
It is independent and avoids $A$ and $q$. Blockage forces a top
through $q$ meeting $L$ only at $q$ and missing $B$. Its hit on
$A'$ lies in $A$ and is nonadjacent to $q$, proving (1).

In fact every three spokes together with their centre lie in an
induced cube minus one vertex. Take the three witnesses from (1)
in the three orders of the excluded neighbour. Each sees exactly
two of the three neighbours. They are distinct and cannot see the
centre or each other, by triangle-freeness.

If the maximum degree is at most two, connectedness and diameter
at most two leave a path of order at most three or a four- or
five-cycle. All have independence at most two. Otherwise every
neighbour of a vertex of degree at least three also has degree
at least three by the cube condition. Connectedness gives minimum
degree at least three.

## 2. The second neighbourhood is an antichain

Choose $y$ of minimum degree $d$. Write $R=N_T(y)$,
$S=V(T)-N_T[y]$, and $B_s=R\cap N_T(s)$ for $s\in S$.

* Each $B_s$ has at least two points. Take a common neighbour $x$
  of $s,y$ by diameter and apply (1) to $s,y$ and a third neighbour
  of $x$. This gives a common neighbour other than $x$.
* The $B_s$ form an antichain with no repetitions. If
  $B_s\subseteq B_t$ for distinct $s,t$, take $x\in B_s$.
  At $x$ apply (1) to $s,y$ excluding $t$. This contradicts
  the inclusion.
* For every pair $i,j$ in $R$ and every third point $k$ of $R$
  there is a support containing $i,j$ and omitting $k$, by (1)
  at $y$. In particular there are multiple supports and none
  equals $R$.
* Adjacent vertices of $S$ have disjoint supports. Thus each
  support $B$ needs at least $d-|B|$ other supports contained
  in $R-B$, to give that vertex its minimum degree.

If $1\le |R-B|\le2$ this last requirement is impossible. The
complement has at most one subset of size at least two, and none
when it has size one. Thus $2\le |B|\le d-3$, ruling out $d=3,4$.
For a complement of size three the required three subsets can
only be its three pairs, by the antichain condition. Each is then
a forced neighbour.

## 3. Degrees five and six

If $d=5$, all ten pairs occur as supports. All disjoint pairs
are adjacent by the size-three complement rule. Consider an edge
$yi$ with $i\in R$. Criticality would require an independent
$(b-1)$-set in $S$ avoiding all supports containing $i$, by dropping
$y,i$ from a new independent $(b+1)$-set. On the six remaining
pairs there is a perfect matching of disjoint pairs. Thus at most
three can be taken. But $b\ge d=5$ since $R$ is independent.

Now let $d=6$. If all supports are pairs, all fifteen must occur.
Two disjoint pairs in $S$ must be adjacent. Otherwise they have
at most one common neighbour, namely the complementary pair,
whereas every nonadjacent pair must have at least two, by the
first argument of §2 applied with that pair in the roles of
$y,s$. Three disjoint pairs would now form a triangle.

It remains that a triple occurs, say $123$ in $R=\{1,\ldots,6\}$.
Then $45,46,56$ occur. A support witnessing $12$ while omitting
3 must be a triple by the antichain condition. By relabelling
take it to be $124$, forcing $35,36,56$. A support witnessing
$13$ while omitting 2 now must be $134$, since $135,136$ contain
existing pairs. Likewise $234$ occurs. These triples force all
pairs $i5,i6$ for $1\le i\le4$. The resulting four triples and
nine pairs are the entire family. All remaining candidates are
comparable to an existing support.

Consider $y5$. The supports avoiding 5 are the four triples in
$1234$ and the four pairs $i6$. The triple omitting $i$ is
adjacent to $i6$ by its size-three complement rule. Again there
is a perfect matching, so at most four can be taken, whereas
criticality requires $b-1\ge5$. This finishes the proof.

## Consequence for the exterior

In any failed alternating-root repair, **every** triangle-free
three-site graph over $J$ of cap $b$ must have minimum degree at
least seven and obey (1). In particular if $\delta(J)\le3$,
the existence of any three-site graph already suffices. In a
three-site graph whose sites are independent, each of their
rows must have at least seven points to escape this theorem.
The hypotheses apply to the constructed core at the smaller cap.

The same argument applies back at the general degree-three step.
For a triangle-free side $H$ of cap $b+1$ and vertex $v$ of degree
three, put $J=H-N_H[v]$. Its independence is at most $b$. If
$J$ has just one available independent top transversal $X$, insert
a vertex with row $X$. The resulting graph of cap $b$ qualifies
whenever $|X|\le6$ or some vertex in $J$ had degree at most five.
The four additional vertices then give $|H|+1$ vertices at cap
$b+1$, keeping $J$ induced. At a degree-two root one can use the
same theorem directly on the closed-neighbourhood deletion when
it has a vertex of degree at most six.

In particular, if even one extremal triangle-free graph at cap
$b$ has minimum degree at most six then $M_3(b+1)\ge M_3(b)+4$.
There is no assumption that such an extremal graph always exists.

[The finite check](four.py) independently enumerates the residual
support families through degree six. The theorem itself uses
only the arguments above.

The check also constructs the extension for the graph with differences
$\pm1,\pm5$ modulo 13. This graph is edge-critical and has diameter
two. Use the path $1,0,12$ and $q=5$. The script checks the whole
17-vertex graph at cap five. It checks the residual examples on
16 and 20 vertices by retaining every permitted edge and carrying
out the noncritical-edge construction. All three checks test that
the complete original induced graph survives.
