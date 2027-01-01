# Completing back into a prescribed maximum

[PaymentCeiling](PaymentCeiling.md) obtained near-total payments by
choosing the reference **after** the insertion. Here fix an arbitrary
maximum $R$ first. There is a one-sided exchange test against every
disjoint near-maximum $T$. It needs no price hypotheses with other
references and no clearing of the graph.

If a positive fraction of outsiders have bipartite links on $R\cup T$,
the prescribed maximum receives a payment $\Omega(C/\log^2 C)$.
More generally, only a sparse set of nominated edges needs both
colour constraints. The obstruction requires odd cycles and actual
mixed witnesses on the same two sets. This is a test for a safe
insertion, with no changes of edge signs.

## 1. The finite alternative

Let $G$ be four-clique-free with safe rank $C$. Safety excludes
original bare edges and triangles. Fix a maximum $R$, a disjoint safe
$T$ with $d=C-|T|$, and let
$$
 p(Y)=\min\{|D|:D\subseteq R,\ (R-D)\cup Y\text{ safe}\},
 \qquad H_T=\max_{Y\subseteq T}(p(Y)-|Y|-d).
$$
Taking $Y=T$ gives $H_T\ge-d$, since $p(T)\ge |T|$ by the cap.
Equality can occur on a single triangle with $|T|=1$ and $|R|=2$.
The estimates below use $H_T+d\ge0$. This is the disjoint
payment with inserting set $T$ and reference $R$.
For each $Y$ this payment is at most the corresponding score in
[SeedPayment](SeedPayment.md#1-maximize-above-the-given-insertion).
A blocker of a point on the opposite set is a bare neighbour or
the opposite pair of a triangle there.

Use the following construction with arbitrary greedy choices.

1. On $R$ successively reserve two disjoint remaining blockers of
   any one $t\in T$ while possible, removing their points. An owner
   can recur. Write $Z$ for all removed points and $R'=R-Z$.
2. For each $t$ with a blocker on $R'$ nominate one common point
   of all such blockers. For each $r\in R'$ with a blocker on $T$
   choose just **one** such blocker and nominate all its points.
   Use $P$ for the union of the nominated edges across $R',T$.

If step 1 runs for $l$ rounds, its owners $Y$ have $p(Y)\ge2l$
and $|Y|\le l$. Thus $l\le H_T+d$ and $|Z|\le4(H_T+d)$.
The common point in step 2 exists since an intersecting family
of singletons and pairs without a common point would contain a
triangle in a neighbourhood. We have $|P|\le3C$.

For each outsider $x\notin R\cup T$ use the graph
$L_x=G[N(x)\cap(R'\cup T)]$. Mark a subset of its vertices for
omission under the following clauses.

* Every original bare neighbour of $x$ in this graph must be omitted.
* Each edge has at least one omitted end.
* Each edge in $P$ has at most one omitted end.

In particular bare neighbours are isolates in $L_x$. For fixed nominations this
is 2-SAT and a bipartite link always passes. Allow a fresh
choice of all nominations for each outsider. A point passes
if **some** such choice works. Let $B$ be **any** set
of passing outsiders and put $b=|B|$. Then
$$
 \boxed{\quad
   \frac{b^2}{(C+1)b+6C^3}
       \ \le\ H_T+2d+|Z|\ \le\ 5H_T+6d .
 \quad}                                                           \tag{1}
$$
Use zero for an empty pool. The proof constructs the payment.
It is enough to test $Y=T$, the owners of step 1, and one further
subset of $T$ given below. In particular the greedy procedure
does not need to know $H_T$.

## 2. One completion for all the insertions

Fix any satisfying assignment at each passing point. Denote the
omitted vertices on $R'$ by $U_x$, those on $T$ by $D_x$.
For this point record the targets of the nominations **from**
the points of $U_x\cup D_x$, calling their union $W_x$.
Nominations now depend on $x$. We have
$$
 W_x\cap(U_x\cup D_x)=\varnothing,\qquad
 \sum_x|W_x|\le\sum_x(2|U_x|+|D_x|)\le3C^2
$$
by the last clause and the degree bound $C$ from neighbourhood
safety. On $B$ take the original graph and add an edge $xy$
whenever $W_x$ meets $U_y\cup D_y$, in either direction.
Each target has at most $C$ users omitting it, since those
users are neighbours. Hence at most $3C^3$ edges are added.
The random ordering bound gives an independent set $X$ of
size at least the left side of (1), by keeping vertices earlier
than their neighbours and summing reciprocal closed degrees.
All the edges added here serve only to choose $X$.

Set $U=\bigcup_{x\in X}U_x$, $D=\bigcup_{x\in X}D_x$ and
$Y=T-D$. There is **no** nomination from any omitted point to an omitted
point when using the nominations of a requester of the first
omission. This holds even across different requests. Complete $Y$
with a largest $A\subseteq R$ safe with it, so $|A|=C-p(Y)$.

**Return lemma.** The set $(A\cap U)\cup T$ is safe. In fact
if $r\in A\cap U$ had a blocker on $T$, its blocker chosen by a requester of its omission
would be wholly in $Y$ since its nominated edges avoid $D$.
This contradicts the completion. A triangle with two vertices
in $A\cap U$ and one $t\in T$ must have $t\in D$ by the same
completion. Both vertices are in $R'$, so one of them is the
common point nominated by $t$ for any requester of its omission,
again impossible. Internal safety
is inherited. Consequently $|A\cap U|\le d$.

Now
$$
                    Y\cup(A-(Z\cup U))\cup X
$$
is safe. A new conflict needs just one member of $X$ by
independence, and its bare or triangle obstruction was hit by
that member's own clauses or by $Z$. Therefore
$$
            p(Y)-|Y|-d\ \ge\ |X|-2d-|Z|.                          \tag{2}
$$
This proves (1). It is legitimate to complete only after all
the omissions are combined. Completing each outsider separately
would not prove (2).

The construction extends [FreeExchanges](FreeExchanges.md) in
a different direction. Both orientations of mixed triangles
are allowed and no pre-existing collection of freely switchable
pairs is needed. Unlike the global low-price hypothesis in
[ExchangePrices](ExchangePrices.md), the upper bound being
tested here is only on subsets of this one $T$ against $R$.

## 3. What a failed test requires

Fix any nominations. In a component of $L_x$ one can omit all the $R'$ points and
retain the $T$ points if there are no internal $T$ edges,
and conversely. Treat bare isolates separately. A failing
component therefore has edges internal to both sets. We can restrict further to the endpoints of nominated link edges. Omit every vertex not incident
to any nominated link edge. These omissions can only help.
In the induced graph on the remaining endpoints, a connected
component with edges internal to just one shore still passes
by omitting that shore. A bipartite component passes as well.
Thus some single component on these endpoints is nonbipartite
and has internal edges on both shores.

Equivalently, use the connected components of $P$ restricted
to the link, excluding isolates. Each has just two choices,
omit its $R'$ side or its $T$ side. Call the first choice one.
A mixed link edge from the $R'$ side of component $i$ to the
$T$ side of component $j$ requires $j\Rightarrow i$. An internal
$R'$ edge requires at least one of its two component bits to be
one, and an internal $T$ edge requires at least one zero.
Repeated indices are allowed. This smaller formula is exact.
Each nominated link edge $rt$ also has an actual tip in
$R'\cup T$ since a nominated bare edge could not lie in $L_x$.
That tip is nonadjacent to $x$ by four-clique-freeness.

## 4. Ramsey order and simultaneous scope

At a least failing cap take $n>M(C)$, where $M$ denotes the
triangle-free Ramsey order. For **every** given maximum $R$ we
can take $T$ intrinsically maximum after deleting $R$ and any
additional set with total deletion $k=o(C^2/\log^5 C)$.
Intrinsic safety implies original safety. If $d>0$ then
$M(d)\le M(C)-M(C-d)<k$ by disjoint union and smaller-cap
comparison. By [Ramsey growth](RankLoss.md) this gives
$d=o(C/\log^2 C)$, also true at zero deficit.

As $n=\Omega(C^2/\log C)$, any $b=\Omega(n)$ gives
$H_T=\Omega(C/\log^2 C)$ by (1). Conversely if all disjoint
payments against this $R$ are at most $H$, then for every $T$
and every cleaning as above,
$$
                 b=O(C(H+d)+C^{3/2}\sqrt{H+d}).                   \tag{3}
$$
For $H\le C^{1-\epsilon}$ with $0<\epsilon<1/2$, take
$\lfloor C^\beta\rfloor$ disjoint successive intrinsic maxima
outside $R$ with $0<\beta<\epsilon/2$. Each deficit is
$O(C^{(1+\beta)/2}\sqrt{\log C})$. For simultaneous use of
(3) require also $\beta<1/5$. Indeed the sum of exceptional
proportions is then
$$
 O\!\left(C^{\beta-\epsilon/2}\log C+
          C^{(5\beta-1)/4}\log^{5/4} C\right)=o(1).
$$
The banks themselves use $o(n)$ points. Thus almost every
outsider fails simultaneously on every bank in this list,
with **every** choice of nominations, including choices made
after seeing the outsider. The exceptional set can depend on
the list of banks and on the cleanings. In particular the common outsiders see
a nominated mixed edge with a real second tip in every
comparison, and internal edges of both kinds on its component
as in §3. No identification of separately optimized graphs
is used.

In particular, at any of these unsuccessful points the
following contacts are compulsory. On the $R'$ side count $r$
exactly when either **every** available reverse blocker (from a
nonempty list) meets $N(x)$, or some $t\in T\cap N(x)$ has
$r$ as a possible forward target. The counted set inside $N(x)$
must contain an edge. Indeed choose a reverse blocker avoiding
$N(x)$ whenever possible, then use the endpoint restriction in
§3. The analogous statement holds on the other side with
the two nomination rules interchanged.

This isolates an obstruction to obtaining a large payment on
a **fixed** reference. It does not force that payment in the
nonbipartite case or show that such a payment has an affordable
clearing. No order gain is claimed from (1) alone.

[Checks](prescribed_completion.py) test the two forms of the
clauses, joint return, finite price and local controls. A seven-cycle
with all its mixed edges nominated still passes for the displayed
shore placement. A mixed path with a chord inside each shore fails
even with adaptive nominations. These link controls only require
safe shores, without the maximum-order or maximum-size hypotheses.
