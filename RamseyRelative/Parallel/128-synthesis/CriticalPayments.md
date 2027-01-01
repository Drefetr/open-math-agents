# Fractional weight from every independent opening

Every independent pool supplies fractional answers once we open it.
The issue is physical overlap. We can first thin the original
blockers down to a common minimal list, then force a large packing
on the surviving entries. Every entry used has a private witness
in one fixed graph. The depth of the witnesses is adjustable.

For example let $t$ independent pivots be given in a graph of maximum
order at safe cap $C$. For fixed positive integer $h$ and sufficiently
large $t$, there are $\Omega_h(t^2/\log t)$ records with disjoint
exterior supports of bounded size. Each is either a common point
of two pivot rows or a crossing obstruction with a distinct pivot
pair. Each participating row point belongs to an original blocker
which is the **only retained blocker of its pivot** in some safe
exterior selection of deficit at most $(t-1)/h$. At positive deficit
$d$, that same selection contains distinct omitted contacts for
at least $(h-1)d$ pivots. Such selections may differ between entries.

The pair restriction is on the crossing records. In this theorem
overlap records may repeat pivot pairs. The complementary
[distinct-pair estimate](ActiveContacts.md) has a different scale.

## 1. A common decreasing family of lists

Let $G$ be four-clique-free of order $L(C)-k$, where $L(C)$ is
maximum order at safe cap $C$. A safe selection avoids bare edges
and triangles. Open independent pivots $I$, $|I|=t$, and pay any
preliminary deletion $Y$ outside them. Put $V=V(G)-(I\cup Y)$.
On $V\cup I$ use the graph $K$ of [ActiveContacts §1](ActiveContacts.md)
with exterior $V$. Recall its construction. Keep $G[V]$ and the
original bare pivot contacts. For an exterior edge with an exterior
tip, restore both contacts of every pivot seeing its ends in $G$.
Whenever some pivot sees both ends in the current graph, restore
them for every such original pivot. Take the least closure.
Every $K$-safe selection is originally safe, and every marked
pivot contact in $K$ comes with the bounded evidence of that note.

Use **all** $K$-safe selections $S\subseteq V$, retaining support from
$I$ even though it cannot be selected. Put $d(S)=C-|S|$. For each
$i\in I$ begin with the list $\mathcal B_i^0$ of singleton bare
neighbours in $K$ and pairs $xy$ with $ixy$ a triangle of $K$.
Each is an actual original blocker. For sublists $\mathcal B_i$ write
$$
 A(S)=\{i:\text{no member of }\mathcal B_i\text{ lies in }S\}.
$$
With full lists, $|A(S)|\le d(S)$ by simultaneous return of all
these pivots.

For $h=1,2,\ldots$, delete individual list entries while preserving
$$
                       |A_h(S)|\le h d(S)\qquad\text{for all }S,    \tag{1}
$$
where $A_h$ uses the current lists. Start each level with the
previous terminal lists. Feasibility persists on raising $h$.
Stop each level when no single deletion works. Choices are arbitrary
and the procedure is finite at each level. This is an existence
argument without a requirement to enumerate selections.

For **each** remaining $B\in\mathcal B_i^h$ some $S$ has
$$
 B\subseteq S,\qquad
 \{B'\in\mathcal B_i^h:B'\subseteq S\}=\{B\},\qquad
 |A_h(S)|=h d(S)\le t-1.                                          \tag{2}
$$
Indeed erasing this entry must increase the integer left side by
one past its bound on that selection. Any entry surviving level
$h$ has such a witness at every earlier level in the same graph.
For $h\ge t$ only exact maxima can certify entries.

**At unit weight in an extremizer.** Suppose $Y$ is empty and
at maximum order we minimize marks, then bare edges, as in
[DistanceRecovery](DistanceRecovery.md). For every feasible
level-one thinning, the union of each pivot's remaining entries
is its **entire original neighbourhood**. In particular every
original incidence belongs to an entry with (2) in any minimal
level-one system.

To see this, replace all pivot rows at once by those unions,
with pivots still independent. The result is a spanning subgraph
of $K$ and of $G$. The exterior part $S$ of a safe selection is
safe in $K$ since no exterior edge changed and no support was
added. Every selected pivot answers its retained list, since
singleton contacts stay bare and a retained pair still makes
a triangle there. Thus (1) at $h=1$ gives cap at most $C$.
Deleting any marked edge of $G$ reduces marks, and if only
bare edges were deleted the bare count falls. Both are impossible.
This argument forces incidence coverage, not retention of every
pair in a link.

## 2. Two simultaneous matchings on a tight selection

Fix a single tight $S$, write $d=d(S)$ and $A=A_h(S)$.

* For each pivot outside $A$ and every retained blocker contained
  in $S$, choose either of its points (its point for a singleton).
  These projections support an assignment of **every** pivot
  outside $A$ to one chosen point, with load at most $h$. Indeed
  for $J\subseteq I-A$ remove all points chosen for $J$ from $S$.
  If there are $z$ such points, at least $hd+|J|$ pivots now
  answer. By (1) this is at most $h(d+z)$. Apply Hall with $h$
  copies per point. In particular a point can occur in the sole
  retained blocker of at most $h$ pivots on this $S$, by directing
  all those blockers to that point.
* Choose $T\subseteq I-A$ and $Z\subseteq S$ hitting every retained
  blocker in $S$ of the pivots in $T$. Project every **discarded**
  blocker of $A\cup T$ contained in $S-Z$ onto any one of its points.
  These projections have a matching of size at least
  $$
                    (h-1)d+|T|-|Z|.                                \tag{3}
  $$
  For $J\subseteq A\cup T$, remove from $S-Z$ all projected
  neighbours of $J$. All of $J$ can return to what is left in
  $G$ by the full-list rule. Thus there are at least $|J|-d-|Z|$
  neighbours. Apply Hall with $d+|Z|$ common dummies.

The assignments need not be disjoint from one another. Equation
(3) with $T=Z=\varnothing$ gives the omitted contacts in the
summary. If two pivots have their sole retained blockers through
one point of the same witness, taking both in $T$ and just that
point in $Z$ forces one more omitted contact. When $h=1$ such
a shared witness is impossible by the first matching.

## 3. Pricing the remaining interactions

Keep one level and write $w=t/h$. Its entries supply weight $1/h$
per pivot by (1). The following procedure records the cost of
realizing that weight. Retain all witnesses (2) in the frozen $K$.

For a current set of unspent exterior points, the row of each
pivot is the union of its retained blockers **wholly** unspent.
Recompute the activation closure $K'$ of §1 on the unspent
exterior, keeping all pivots, and omit any pair from the row rule
if its pivot contacts are no longer active there. The resulting
row is safe in $K'$, being a subset of a neighbourhood. Every
singleton is isolated there and every pair is an edge. A pass
at this row therefore answers the pivot for exterior selections
safe in $K'$ and avoiding spent points. Entries meeting a spent
point cannot block such a selection. A surviving pair omitted due
to inactivity is **bare in $K'$**, since any tip there would restore
both pivot contacts by the closure. And any $K'$-safe exterior
selection is safe in $K$ since the exterior graph is induced
and activation is monotone under deletion. Thus (1) still applies
without recomputing a single list or witness. Recompute the rows
by this rule after each step. They only shrink.

1. While two rows share a point, use it with one current blocker
   containing it from each pivot. Reserve the two whole blockers.
2. After disjointness, list bare edges and triangles of the current $K'$ inside
   the union of rows, and edges of that union incident to row
   isolates. Each obstruction meets at least two rows. Choose a
   crossing pair of its points and project onto their pivots.
   Take a record whenever the projected pair is unused in this
   phase. Reserve the whole obstruction and one current blocker
   per obstruction point containing it in its row. Repeat until
   all remaining projections are used.

At each step include the bounded evidence of
[ActiveContacts §2](ActiveContacts.md) in the **current** closure
for every incidence of the chosen blockers. Each incidence uses
at most four exterior points including the contact itself. There
are at most three blockers with at most two points apiece, so a
record costs at most 24 exterior points. Spend this whole set
before recomputing. In particular every marked incidence has a
diamond there, possibly with an additional pivot tip. The charged
exterior evidence is disjoint across records. An entire recursive
activation history is not charged.

Write $l,m$ for the numbers of overlap and crossing records.
At termination let $F$ consist of the $m$ projected crossing pairs.
Every independent request in $F$ has safe row union in the terminal $K'$ with
the row isolates preserved. Indeed any violation supplies a
remaining projection. All rows are now disjoint.

Put $s=\lfloor w/20\rfloor,\ b=\lfloor s/4\rfloor$,
$N=M(b)-b,\ q=\lceil2b^2/N\rceil$ as in
[WeightedAnswers](WeightedAnswers.md), with $M$ triangle-free
Ramsey order. For large $w$,
$$
 \boxed{\quad m/h>s^2/(2048q)\quad\text{or}\quad
             k+t+|Y|+24(l+m)\ge N/4 .\quad}                        \tag{4}
$$
In fact apply the weighted forest construction to these rows with
conflict cost $m/h$. Use the terminal graph $K'$ for row tests,
and install into its exterior after all reservations. Old bare
edges of $K'$ cannot acquire a tip, so the exterior part of any
safe selection is safe in $K'$ even if a lost support has returned.
It answers every used pivot. Condition (1) pays for the selected
sites, giving at least $N/4$ sites if the first alternative fails.
Maximum order bounds their count by $k+t+|Y|+24(l+m)$. This explains
the charge for opening **all** pivots just once.

Consequently
$$
            k+t+|Y|+l+m=\Omega\left(\frac{w^2}{\log w}\right).
$$
For fixed $h$ this gives the claimed packing at maximum order.
More generally, for any fixed $0<\epsilon<1/2$, taking
$h=\lfloor t^{1/2-\epsilon}\rfloor$ with $k=|Y|=0$ forces
$\Omega_\epsilon(t^{1+2\epsilon}/\log t)$ records with private
witness deficits at most $(1+o(1))t^{1/2+\epsilon}$.

### Distribution over the same pivot pool

The proof works without changing any lists on restricting to
any subpool. Keep all pivots open, restrict (1) on the left, and
replace $w$ by the subpool size divided by $h$. In particular
when $k+|Y|+t=o(w^2/\log w)$ one may distribute the packing
so no row owner is used more than $\lceil w^2/(t\log w)\rceil$ times
up to an additive constant. Retire a pivot at this load and remove
its row, counting the owners of the selected rows only. If at least half
retire, at most three pivot uses per step give the claimed order
of growth directly. Otherwise more than half remain and the same
proof applies to their rows with all existing reservations paid.
Disjointness persists on retirement and each used crossing pair
is still charged at most once.

## 4. Scope

A private witness here is relative to the thinned lists. It may
contain additional original blockers that were discarded, and
the witnessing selections need not avoid reservations made later
or earlier. The matching in §2 measures part of exactly that
distinction. The theorem supplies feasible fractional weight
directly from a graph with no hypothesis on the pattern of
contacts. It leaves open how to make the overlap and crossing
cost small enough to beat the opening.

[Finite checks](critical_payments.py) accompany the paper proof.
