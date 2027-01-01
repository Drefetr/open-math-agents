# A common deletion for confined maximum traces

In the independent-row case of [CandidateReset](CandidateReset.md)
a two-colouring can fail even when **every** $p$-subset is a
maximum trace. We use an ordered version of [AnchorFibres](AnchorFibres.md)
at unchanged cap. The relevant traces must now occur through
specified vertices and lie in specified regions of the row.
One deletion hitting all such witnesses is paid for by the
whole list of vertices. Section 4 gives an unbounded gain with
the complete trace obstruction still present after deletion.

## 1. A fixed family for both tests

Let $H$ be four-clique-free at safe cap $c$. Safe means avoiding
triangles and bare edges. Fix $W\subseteq V(H)$ and independent
$D\subseteq W$. Use $r$ safe packet rows in $W$, counting
multiplicity. A set is compatible with a row when it contains
neither an isolate nor an edge of the induced row. Write $u(R)$
for the number compatible. Throughout use safety frozen in $H$.
Assume for integers $h\ge1$, $p\ge1$ and every safe $R\subseteq W$
$$
\begin{aligned}
 R\cap D=\varnothing &\implies |R|+u(R)\le c-h,\\
 u(R)>0 &\implies |R|+u(R)\le c-1,\\
 |R|=c &\implies |R\cap D|\ge p .
\end{aligned}                                                     \tag{1}
$$
Write $n_0=|W|+r+h$. This order is attainable by installing the
packets and $h$ independent sites seeing $D$. At equality in
CandidateReset use $W=V(H)-B$, $|B|=t$, $h=p+t-r$,
$o+r+1\le p$. The first line follows by inserting all owners
without blocked packets, the second by dropping at most $o$
points to become clear, and the third by dropping the trace.
Thus $n_0=|H|+p$. The case $W=V(H)$ with no packets and $h=p$
is also useful.

Let $\mathcal T$ be the family of size-$c$ safe selections in
$W$, with $S(T)=T\cap D$. A two-colouring splitting all $S(T)$
allows replacing one full site by an edge with the two colour
classes as rows. At most one endpoint can be used and (1) pays
except possibly at size $c$, where neither is usable. Thus if
$n_0=L(c)$, maximum possible order, the traces are not
two-colourable. In particular over **distinct** traces
$$
                  \sum_S 2^{1-|S|}\ge1 .
$$
This follows by colouring independently and taking a union
bound. It requires at least $2^{p-1}$ traces. For this argument
one can even restrict to maxima safe with the actual packet
and full-site supports on $W$ since independent subrows of $D$
never supply tips.

## 2. Conditional traces and the gain

Take an ordered independent list $P$ of $l$ vertices in $W-D$
outside every packet. Write $N_i=N_H(i)\cap W$ and require these
links pairwise disjoint. Edges **between** the links are allowed.
Take any common deletion $Y\subseteq W-P$, possibly meeting $D$.
One can also start with links disjoint only after deletion, by
using $W-Y$ in place of $W$ and restricting rows and $D$.
Restriction can only add blocking isolates on surviving vertices,
so (1) passes to this restriction.

For $A\subseteq P$ put $U_A=D\cap N_H(A)$. Set
$$
 Z_i=D\cap N_H[N_i],\qquad
 F_i=Z_i\cup U_{\{j:j<i\}} .
$$
Here $<$ refers to the order in $P$ and closed neighbourhoods
include their argument. Use just the following witnesses in
$\mathcal T$:

* an anchor witness has $S(T)\subseteq U_P$,
* a witness at $i$ has $i\in T$ and $S(T)\subseteq F_i$.

**Theorem.** If $Y$ meets every listed witness, then
$$
                         L(c)\ge n_0+l-|Y|.                       \tag{2}
$$
These are sufficient tests. One may hit the full sets $T$, not just their traces. In the
version recomputing the links after deletion it suffices that
no listed witness avoiding $Y$ remains, with the right side
still using the original $n_0$.

**Installation.** Keep $H[W-Y]$, the restricted packets and
$h-1$ full sites on $D-Y$. Add an anchor with row
$$
                      P\cup(D-U_P)
$$
and for each $i$ a site $z_i$ with row
$$
               N_i\ \cup\ \{j:j<i\}\ \cup\ (D-F_i).
$$
Restrict all rows off $Y$. There are no site-site edges.
The anchor row is independent. In the other rows the last
two parts are independent and anticomplete to each other
and to the link, by disjointness of links and the definitions.
Link edges already have their owner as a tip. All rows are
safe, so no four-clique appears and no original bare edge
acquires a tip. The old part $R$ of an output safe selection
is originally safe. If a packet site is used, $R$ is compatible
with the original packet.

**Decoding.** For each selected $z_i$ with $i\notin R$, insert
$i$ into $R$. Every bare neighbour would be an isolated contact
in the site row, and any selected link edge would form a
triangle with the site. Thus the resulting $T$ is originally
safe by independence of $P$. Its trace and compatible packet
count are unchanged. At most one extra site remains to pay:

* A selected anchor excludes all of $P$ from $R$.
* If $i\in R$ and $z_i$ is selected, no later $z_j$ can be
  selected because $i$ is isolated in its row.

With empty trace the first line of (1) pays even for the extra
site, using $h-1$ full copies. With nonempty trace and any
packet used the second line pays. Otherwise an excess requires
$|T|=c$ and the extra site. The anchor then forces the trace
into $U_P$, or a doubled $i$ forces it into $F_i$. In both
cases $T$ avoids $Y$ and is one of the excluded witnesses.
This proves (2) with one fixed output for all selections.

### Exact test by the first occupied label

Still with $Y$ disjoint from $P$, take the size-$c$ sets $T$
in $W-Y$ safe with witnesses frozen in the output. This family
does not depend on the ordering. The only tips added to old
edges by the new rows other than packets are on link edges,
already supported by their owners. The output exceeds cap
**if and only if** some such $T$ passes this test:

* If $T$ misses $P$, require $S(T)\subseteq U_P$.
* Otherwise let $i$ be the first member of $P$ in $T$.
  Require $S(T)\subseteq F_i$.

Indeed the decoded $T$ above is safe with output witnesses.
For any restored $i$, a neighbour in $R$ needed a tip on its
contact to $z_i$. That tip is in the surviving link and also
supports its edge to $i$. Link pairs were already excluded.
In an excess, if $T$ meets $P$, the first occupied label must
have its copy selected. This is immediate for an anchor excess
since all occupied labels were restored. For a double at $j$,
all earlier occupied labels were restored since the site $z_j$
excludes them from $R$. The selected first copy enforces the
trace test. Conversely add the anchor when $T$ misses $P$,
or add just $z_i$ at the first occupied label. In the latter
case no earlier label is present. Every selected neighbour of
$i$ has a supporting tip in the surviving link, since no new
site supports an edge incident to $i$. Thus its contact to
$z_i$ is also supported. No selected link pair is possible
and the trace avoids the rest of the row. This gives an
actual excess in either case.

## 3. Simultaneous consequences at full order

Suppose $n_0=L(c)$ and $|U_P|<p$. There are no anchor witnesses.
**One can delete labels and still keep their copies.** Take
any nonempty sublist $A$ and put $P-A$ last. Delete all of
$P-A$ as old vertices, plus any $Y\subseteq W-P$ of size
less than $|A|$. Keep all $l$ sites $z_i$ and restrict rows
off the deletions. This still gains $|A|-|Y|$ vertices.

Run the decoding in the original $H$. A deleted label can
be restored by a selected copy. But an anchor excess is
impossible since $|U_P|<p$. In an excess with a double at
$j$, the doubled label is in $A$ and its presence in $R$
excludes **every** copy of a deleted label, since these come
last. Hence the decoded maximum avoids $P-A$ and $Y$. It
must meet $A$, and at its first occupied label $i$ its trace
lies in $Z_i\cup U_{\{j\in A:j<i\}}$. Thus for every order
on $A$, this restricted family of maxima needs at least
$|A|$ vertices outside $P$ to hit it.

In particular each $i$ has a **private confined maximum**
with $T\cap P=\{i\}$ and $S(T)\subseteq Z_i$. All these
statements use one original graph. For (3) use the larger
witness families defined before (2) for the full order on $P$.

Here is one way to retain actual traces in the conclusion.
Put $b=p-|U_P|$ and
$$
 K_i=\bigcup_{T\text{ witness at }i} (S(T)-U_P).
$$
Then
$$
                 \left|\bigcup_{i\in A}K_i\right|
                       \ge |A|+b-1\qquad(\varnothing\ne A\subseteq P).
                                                                    \tag{3}
$$
Every witness contributes at least $b$ points outside $U_P$.
Leaving at most $b-1$ points of this union undeleted hits all
witnesses for $A$, proving (3). After any $b-1$ forbidden
destinations, Hall gives distinct representatives for all
labels. Each is the endpoint of an actual two-edge path from
its label and occurs with that label in a confined maximum.
The interiors are distinct since the links are disjoint.
The maxima certifying different representatives can differ.

For the exact ordering test after a fixed deletion outside $P$,
first reject an anchor obstruction missing $P$. From a prefix
with label set $A$, one may append $i$ precisely when no
output-safe maximum avoiding $A$ contains $i$ and has trace
inside $Z_i\cup U_A$. Reachability from the empty set to $P$
in these subset transitions decides existence, since future
choices cannot change the first occupied label. If $U_P$ is
empty, appending any allowed label only removes demands on
the remaining choices. Greedy appending is then exact.

## 4. Complete traces survive the profitable deletion

Let $l\ge2$, $p\ge2$ and $0\le a\le l-2$. Take independent
$D$ of size at least $2p+a$ and fix $U\subset D$ of size $p+a$.
Use [ContactTables §3](ContactTables.md) to realize on $D$ the
exact deficit $d(S)=\max(0,p-|S|)$ at cap $c_0$. This is
possible since $d(S)+|S|=\max(p,|S|)$ is nondecreasing.

For every label add an edge $x_i y_i$ and join $y_i$ to all
of $U$. For each ordered pair $i\ne j$ add a vertex $w_{ij}$
seeing $x_i$ and its own private leaf. For each unordered pair
join $w_{ij}$ to $w_{ji}$. There are no other new edges.
This triangle-free host has cap $c=c_0+l+l(l-1)$.
Indeed the added disjoint edges $x_i y_i$ and the pendant
edges give this upper bound, attained over **every** trace
optimum by taking all labels and private leaves. Thus (1)
holds with $W=V(H)$, no packets and $h=p$.

Use $P=(x_1,\ldots,x_l)$. The links are disjoint, but every
pair has a length-three path. Here $U_P$ is empty and every
$F_i=U$. Each label really does have confined maxima, for
instance on every $p$-subset of $U$. Delete any $a+1$ points
of $U$. This hits all those witnesses and (2) gains
$l-a-1$ vertices over $|H|+p$. Yet at least $2p-1$ points
remain in $D$, every remaining $p$-subset is still a maximum
trace, and any two-colouring has a monochromatic one.
So the colour-class edge still fails on that same remainder,
even with all witnesses recomputed since the host is
triangle-free. The separation concerns that test on $D$,
not every possible pair of exterior rows.

There is also a deletion **outside** $D$ costing just one.
Every confined maximum has a nonempty trace in $U$, so misses
all $y_i$ and must use every $x_i$ to attain the matching bound.
Delete one $x_i$, put it last and keep its copy. The preceding
decoding rules out an excess, gaining $l-1$ while preserving
all contacts in $D$. In the remaining old graph the cap can
drop on those confined traces. The two-colouring obstruction
still holds if $|D-U|\ge2p-1$, since on traces disjoint from
$U$ the deleted label can be replaced by its $y_i$.

This family is below extremal order. The universal issue is
whether a first failure supplies labels and a deletion passing
(2), or a different way to exploit the confined maxima.
[Checks](trace_anchors.py) test actual installations, ordering,
and the separation. No fixed-cap search is used.
