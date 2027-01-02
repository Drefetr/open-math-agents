# Paying for missing relay contacts once

A selected site may fail to guard **every** relay. Dropping a
single point from the old selection can still restore them all.
We give a recovery theorem at arbitrary slack and a family where
this gains $b$ vertices while even the pooled test of
[RelayRecovery](RelayRecovery.md) cannot gain one on the same
domain. At a tight deletion the failure certificates are
matchings into a single actual selection. A triangle split across
two sites must supply distinct representatives on **both** sides.

## 1. The installation and a matching test

Let $G$ be four-clique-free of safe cap $C$, excluding triangles
and edges without tips. Put $R=G-E$ of cap at most $c=C-d$.
Choose disjoint relays $P\subseteq V(R)$ and terminals
$A\subseteq E$ with $P\cup A$ independent in $G$.
Write $p=|P|$, $W=V(R)-P$. All site rows are in $W$ and safe
in $R$. A row passes on $T$ when $T$ misses its induced isolates
and contains no edge of the row. A blocker at a label is a bare
neighbour singleton or an opposite edge of a triangle.
A row tests it if it pins a point as an isolate or contains
the opposite edge.

Replace $P$ by $m=p+b$ mutually nonadjacent sites with $b>0$.
For any selected site list $J$, let $a(J)$ count the terminals
whose blockers in $G$ wholly in $W$ are all tested by this list.
For the smaller-cap comparison use $b=M(c)-|R|+1$ when the
slack is nonnegative. A successful installation then exceeds
triangle-free order at cap $c$.

Fix a safe exterior selection $T$ in $R$ passing the selected
rows. For each relay and each of its blockers in $R$ contained
in $T$, project that blocker to any one of its points. Draw
the resulting bipartite graph from $P$ to $T$ and write $\nu$
for its matching number. Then
$$
                 |T|\le c-p+\nu-(a(J)-d)_+.                     \tag{1}
$$
Indeed take a minimum vertex cover of size $\nu$ by König.
Drop the covered exterior points and insert all uncovered
relays. Each active blocker has lost a point or its requesting
relay, so this selection is safe in $R$. It also takes all
$a(J)$ terminals in $G$ by independence. Apply both caps.
The projection and cover may change with $T$ and $J$.

Every safe output has such an exterior part, since no site
supports an edge bare in $R$, and a row isolate gives a bare
site contact. Row safety also excludes four-cliques. In
particular an excess on $J$ requires, for **every** projection,
$$
                  \nu\ge p-|J|+1+(a(J)-d)_+.                   \tag{2}
$$
These inequalities apply with original witnesses throughout
when $s_G(V(R))\le c$ and rows are safe in $G$. All sites
still use one fixed wiring. This is a two-cap use of the
[matching exchange](ExteriorExchange.md).

## 2. Special rows and omitted contacts

Let $U=N_R(P)\cap W$ be safe in $R$, with bare neighbours
of any relay isolated in $U$. Use $m-t$ ordinary rows $U$
and $t$ special rows $S_i$. Let $L_i\subseteq U$ meet every
relay blocker in $W$ not tested by $S_i$. For example use
$S_i=(U-L_i)\cup V_i$ where $V_i$ is independent and
anticomplete to the retained part, and disjoint from it.

For a sublist $J$ of special rows let $a(J)$ count terminal
tests using just these rows. Require
$$
               |J|\le t-b+(a(J)-d)_+                            \tag{3}
$$
for all such lists including the empty one. It suffices to
take $t\ge b$ and have each blocker of each of $d+b$ terminals
tested on at least $b$ special rows. With an ordinary site
selected all relays return, so (3) pays even if all ordinary
sites are selected.

For each nonempty special sublist $J$ set
$h_J=p-|J|+1+(a(J)-d)_+$. Failure now requires one such $J$
and one passing $T$ of size at least $c+1-|J|$ such that
for **each** $i\in J$ there is a matching of at least $h_J$
relays to distinct points of $T\cap L_i$ along active blockers.
Indeed project every blocker into $L_i$ and use (2). The
matchings may differ, the selection does not. Thus it suffices
that for each $J$ some $L_i$ in the list has safe rank less
than $h_J$. A useful uniform version with the repetition
hypothesis is
$$
                    \max_i s_R(L_i)\le p+b-t.                   \tag{4}
$$
Here $s_R$ freezes tips in $R$. For $|J|\le t-b$ we have
$h_J\ge p+b-t+1$, and otherwise all $d+b$ terminals are
guarded. For bare relay blockers alone one may use the
**intersection** of the loss lists in (2). For triangles
this last shortcut can be false.

## 3. The tight two-shore case

More generally let $R$ have order $M(c)$ and cap $c$ in a
range where comparison at $c$ holds. Suppose disjoint
independent sets $X,Y$ form a complete bare join and every
maximum in $R$ meets $X\cup Y$. Such a remainder was forced
in [RelayRecovery §4](RelayRecovery.md) at the five-point
deletion. Nothing else about that deletion is needed.

Take any nonempty independent $P$ outside the shores with
$U$ as in Section 2. Put
$$
   L_X=U\cap N_R(X),\qquad L_Y=U\cap N_R(Y).
$$
They are disjoint since a common neighbour would tip a bare
cross edge. Use $p-1$ ordinary rows and two special rows
$$
        X\cup(U-L_X),\qquad Y\cup(U-L_Y).
$$
Overlap of $U$ with the shores is allowed. All of $X$ is
isolated in its row, and likewise for $Y$. Every untested
relay blocker meets the corresponding loss list.

The graph has one vertex too many. No excess can use an
ordinary site. Otherwise all relays return, and an excess
needs all $p+1$ sites, so the restored maximum contains the relays
and avoids $X\cup Y$. This is impossible. Take an excess
of exactly $c+1$ points. There are two possibilities.

* **One special site.** For example on the $X$ row the exterior
  is a maximum of $R$ meeting $Y$ and missing $X$ and $P$.
  There is a matching saturating $P$ into its points in $L_X$
  along active blockers.
* **Both sites.** The exterior has size $c-1$ and misses both
  shores. It is maximum among sets avoiding the shores.
  Every blocker contained in it must meet both loss lists.
  So every such blocker is a pair split between them.
  There are matchings saturating $P$ on both shores of the
  split, in this same exterior. The two matched points at a
  relay need not come from the same triangle.

For the second assertion use (1)'s cover proof with cap $c-1$
on the shore-avoiding returns. All relays remain outside the
shores. In the first case use cap $c$ directly. This proves
both assertions even without ambient terminals.

In particular, with unmarked relays the second case is
impossible. For every such compatible pool one maximum
realizes **all** the matched contacts on one side. They
are not merely points somewhere in the graph. Even allowing
marked relays, if both $|L_X|,|L_Y|<p$, the construction gives
an immediate contradiction. The same holds with safe ranks.
This strengthens testing whether a single relay has no
interference with either shore.

### Why the split case is needed

A local control has edges
$$
 XY,aX,bY,ab,au,bv,wa,wb,wu,wv,fu,fv,gu,gv,ta,tb,tf .
$$
Here the capital letters stand for singleton shores and $w$
is the only relay. The two special rows are $Xbuv$ and
$Yauv$. The cap is five and every maximum meets a shore.
The losses are the disjoint singletons $a,b$. With both sites,
$\{a,b,f,g\}$ passes, and $ab$ still has the outside tip $t$.
All excesses use both sites. The finite check below verifies
these assertions by direct enumeration of the two graphs.
The control is below extremal order. Discarding $t$ would
make $ab$ bare after opening and invalidate the example.

## 4. A linear separation on one opening

Fix $b\ge1$ and $p=b+1$. Use $b$ disjoint bare edges
$X_iY_i$. Two independent points $x,y$ see respectively
all $X_i$ and all $Y_i$. Give each of $x,y$ a private pendant.
Each of $p$ independent relays sees both $x,y$ and has a
private pendant of its own. Finally give **each** $X_i,Y_i$
a separate pendant as a terminal. There are no other edges.
This graph is triangle-free.

Delete the $2b$ terminals to get $R$. Its independence number
is $c=p+2+b$ by the disjoint edges to the pendants and the
$b$ cross edges. Take all pendants and one shore to attain
it. The original rank is $C=p+2+2b$ by the pendant matching,
attained on the pendants. Thus $d=b$.

Here $U$ consists of $x,y$ and all relay pendants. Use one
ordinary row and $b$ copies of each special row of Section 3.
Every terminal blocker is tested $b$ times. The losses are
$\{x\}$ and $\{y\}$, both costing one even though each
point blocks all $p$ relays. Formula (4) applies at equality,
giving a gain of $b$ over $R$ at cap $c$. The cap is attained
by taking all sites and the two pendants of $x,y$.

By contrast no positive gain follows from
[RelayRecovery (1)](RelayRecovery.md) with **any** independent
site rows on this same domain and any subset of the specified
relays opened. Indeed a single row can test at most $b$
terminals by the bare cross edges. Hence each row must fully
test at least one opened relay on its own. It must contain
both $x,y$, so cannot contain any terminal neighbour. No
terminal can be guarded even on the full list, precluding
a surplus. The new gain uses actual exchanges when a shared
blocker is selected. This control demonstrates a separation
of certificates, without claiming Ramsey order or ruling
out different openings.

[Checks](shared_relay_loss.py) recompute the ranks on this
family and test the split-triangle alternative. The universal
step is still to force such a pool or exploit the simultaneous
matching when the installation fails.
