# Two completions after fixing one whole shore

The [diagonal criterion](../Alternating/Split.md) tests two
vertices on opposite shores. Using two vertices of the **same**
shore gives a different criterion. When those two vertices keep
their rows, only the top exterior traces matter for finding the
remaining completions. The conflicting demands of
[Demands](../Alternating/Demands.md) pass this new test on **both**
signs, including the versions with protected traces. The general
criterion is sufficient for a repair allowing arbitrary changes
outside the common exterior.

## 1. The test

Write $P=F-\{v,p,a,a',c,c'\}$ and $J=H[P]$ for one selected
sign. The shores are $a,a'$ and $c,c'$, their exterior rows are
$A,A',D,D'$ respectively, and the retained matching is $ac',a'c$.
Put $b=C-1$ and let $\mathcal M,\mathcal N$ be the independent
$b$-sets and $(b-1)$-sets in $J$. A top transversal here means
an independent subset of $P$ meeting $\mathcal M$.

Each row is a top transversal. Each shore's union meets
$\mathcal N$. These are the [safe insertion tests](../Alternating/Split.md)
with $v$ and one or both members of a shore. In particular
$\alpha(J)\le b$. We have $A\cap D'=A'\cap D=\varnothing$.

**Theorem.** Take any two top transversals $X,Y$ whose union
meets $\mathcal N$. If there are two distinct top transversals
$L_1,L_2$ in $P-(X\cup Y)$ then a triangle-free graph on
$|P|+7=N+1$ vertices at cap $C$ exists with $J$ unchanged.
The top transversals must hit the original $\mathcal M$, even
though their allowed support has been reduced.

**Proof.** Add two nonadjacent sites $u,w$ with rows $X,Y$.
The resulting graph $T$ has independence at most $b$. Indeed
an independent set with one site misses a top transversal and
one with both sites misses the union. A set of the form
$\{u,w\}\cup L$ is an independent transversal at size $b$ in
$T$ exactly when $L$ is one of the allowed exterior transversals.
Any independent $b$-set involving either site is hit automatically.
Thus we have two distinct completions, so apply the
[five-vertex construction](../DegreeThree/Transversals.md#1-the-residual-problem).
It changes no edge inside $T$. This proves the claim.

Take $X=A,Y=A'$ first, and then reverse the shores. One can also
trim the two rows. For $X\subseteq A,Y\subseteq A'$ the exact
requirements on this part are that each meets $\mathcal M$
and their **joint** union meets $\mathcal N$. Testing each trim
against its unmodified companion separately need not check this
joint requirement.

**A useful one-row shortcut.** A single top transversal $L$
in the allowed support suffices if it admits any strict independent
extension there or contains a proper top transversal. Thus if
there is one and the repair fails, it is unique, maximal
independent on the allowed support, and every point $x\in L$
has a private $I\in\mathcal M$ with $I\cap L=\{x\}$.
This uses only the two-site theorem, with no Ramsey extremality
hypothesis.

## 2. Recovering a lost contact from the opposite sign

Fix $X=A,Y=A'$ and define $K=A\cap D$ and $M=A'\cap D'$.
The natural first choices are $D_0=D-K$ and $D'_0=D'-M$,
both in $P-(A\cup A')$. For $D_0$ the **only** outstanding
tests are the top traces missing $D_0$. For each such trace $I$
collect the possible replacements
$$
 B_c(I)=\{y\in I:\ \exists x\in I\cap K,\quad
                 xy,cy\text{ both have the opposite colour}\}.
$$
In particular $y$ does not see $a$ in the host, since $a,c,x,y$
would form a K₄. The set $B_c(I)$ is nonempty. Otherwise one
could adjoin $v,c$ safely to $I$. All $H$-contacts of $c$ into
$I$ are marked via $a$. Any triangle through $c$ in $I+c$
requires an opposite-colour edge $xy$ inside $I$, with one
chosen-colour spoke $cx$. Then $x\in K$, and $cy$ cannot be
chosen because $y$ does not see $a$. This gives the asserted
replacement.

Keep the members of these lists outside
$A\cup A'\cup N_J(D_0)$. Any independent set hitting all
remaining lists can be adjoined to $D_0$ to make a top
transversal. Equivalently one may choose one survivor per list
with no edge between the choices, repetitions allowed. The
version for $c'$ interchanges the primed and unprimed labels.
Two different resulting transversals give the theorem. When
comparing the two lists, one exclusive point in a chosen
transversal that does not see the other endpoint in the host
already guarantees inequality if all replacements are taken
from the witness lists.

For each endpoint separately, failure of this witness rule
therefore forces either a trace whose every witness is excluded
by the other anchor or an edge to the retained row, or a
nonempty system of lists with no independent choice. Using
**all** of $I$ instead of $B_c(I)$ gives the exact test for
enlarging $D_0$ in the allowed support. No near test enters
either rule. Neither argument asserts that arbitrary independent
sets remain safe after the changes.

## 3. One outside transversal and the path

Keep $A,A'$ as anchors. Let $\mathcal Q$ consist of the near
traces avoiding $A\cup D$ or avoiding $A'\cup D'$. The row
$E=N_H(p)\cap P$ is independent and meets $\mathcal Q$. A
missed trace could take the corresponding missing pair and $p$,
exceeding $C$ on this sign.

**One-row criterion.** A top transversal $L$ outside $A\cup A'$
suffices if any independent $Y\subseteq P-L$ hits $\mathcal Q$.
In particular this holds if no member of $\mathcal Q$ meets $L$,
by taking $Y=E-L$.

Indeed keep $H[P\cup W]$ and use the
[path of Boundary §4](../Alternating/Boundary.md#4-a-smaller-change-freeing-the-old-bare-neighbour).
Replace $v,p$ by $x,y,z$ with edges $xy,yz$. Connect $x$ to
$a,a'$ and $L$, $z$ to $c,c'$, and $y$ to $Y$. The disjointness
and independence conditions exclude triangles. Every independent
$C$-set in the part kept uses a missing pair and a member of
$\mathcal Q$, by the row and shore conditions. It cannot take
even one path vertex. Taking both $x,z$ excludes all four old
link vertices and $L$, leaving at most $b-1$ other vertices.
This proves the cap and keeps the common exterior.

**Two trimmed rows suffice even if equal.** If $D_0,D'_0$ are
both top transversals, there is a repair. If distinct, apply §1.
Otherwise use $L=D_0=D'_0$. Every trace in $\mathcal Q$ avoids
$D$ or $D'$, hence avoids $L$. The one-row criterion applies.

Consequently failure forces **a top demand on each shore on each
sign**. For instance, on the shore $c,c'$ a top trace must meet
$D$ only in $K$ or $D'$ only in $M$, with nonempty intersection,
so §2 supplies opposite-colour witnesses. Reverse the roles of
the shores for the other demand. Near demands alone cannot
block a shore, regardless of how they interact on the other one.

**Another choice of middle row.** For any nonempty $S\subseteq L$
such that $N_J(S)$ is independent, take $Y=N_J(S)$. This works
exactly when no member of $\mathcal Q$ contains all of $S$.
Indeed if $Q$ misses $N_J(S)$, any $s\in S-Q$ would extend it
to a top trace still missing the same anchor row, impossible.
Conversely $S\subseteq Q$ implies $Q$ misses $N_J(S)$. Also
$N_J(S)$ avoids $L$ by independence of $L$.

For example one point in $L\cap D\cap D'$ always works by
triangle-freeness. So does a pair in $L$ meeting both $D,D'$
whose combined neighbourhood is independent. If repair fails
despite the existence of $L$, each point of $L$ belongs to
some member of $\mathcal Q$, and some member has its nonempty
$E$-intersection contained in $L$.

**Further opposite-sign constraint.** In general let $Z$ be
the exterior outside all four chosen rows. Every independent
$(b-2)$-set $Q\subseteq Z$ in $J$ contains a shared centre
of the opposite sign for at least one of the two retained
matching edges. Indeed $Q\cup W$ has size $b+2$. There is no
bare violation, no triangle entirely in $W$, and no triangle
with one link vertex and two members of $Q$, since all three
edges would have to be opposite-colour. So some pair of link
vertices has a common neighbour in $Q$, in the opposite colour
at both ends, and its edge is retained on this sign. If $Q$
also misses the row of $p$, both opposite centres are required.
For each three-subset of $W$ insert that subset together with
$p$ into $Q$. There is still no bare violation or extra triangle
at $p$, and the unique retained matching edge in the triple
must supply the common neighbour. This condition also applies
after removing a lone link contact from a near trace. It does
not depend on the coincidence hypothesis.

## 4. All four conflict constructions

Use [Demands §§1–4](../Alternating/Demands.md), with $g_w$ the
guard for $w$. The following two choices for $L_w$, for each
$w=c,c'$, work when the other shore is anchored. They also
work with the shores reversed.

* In the near-demand version take just $\{g_w\}$.
* In the top-demand version use $\{g_w\}$ together with both
  $y_{e,w}$ for the two link edges $e$ incident to $w$.

These are independent and disjoint from the two anchor rows,
and distinct because of the guards. To see the top hitting
claim, an exterior independent set at size $b$ needs four old
vertices plus one per private pair after charging the events.
With a switch selected every event costs at least one pair,
and the original four guards are the only independent old
exterior four-set. Thus a top set contains no switch. If it
uses $j\ge1$ events, it can gain at most
$j-\binom j2\le1$ points from them. The near variant loses
at least two guards, so all four guards are mandatory there.
In the top variant, to miss $g_w$ all events used must be at
$w$, with total gain exactly one. All their own private pairs
are full since the only permitted losses are the constraint
pairs. In particular both $x_e$ and $y_{e,w}$ for any chosen
event must occur, because the event excludes their left mates.
This gives a member of $L_w$ in the top trace. For a demand
at a shared contact the surviving point $y_{e,w}$ is precisely
the opposite witness in §2. Adding the thirteen protecting
pairs cannot change this argument since each contributes at
most one and the cap rises by thirteen.

This gives an alternative repair of the examples. They already
admit a fixed-edge repair. The point here is that the same
shared centres and opposite witnesses defeating the diagonal
tests supply completions in this different construction.

### A two-point choice even with forcing pentagons

For all four [pentagon variants](Opposite.md#3-opposite-triangles-can-force-a-shared-contact-at-every-pair)
there is a still smaller choice using contacts outside the original
link rows. Anchor either shore on either sign. Choose just **one**
vertex $w$ of the other shore. For a nonlast event $i$ with
endpoint different from $w$, let $r_i$ be the right vertex of the
control pair indexed by $i$. Use two different choices of $i$ and
the two rows
$$
                          L_i=\{g_w,r_i\}.
$$
Such indices exist since even the modified construction has
multiple events at each of the other endpoints. Both rows are
independent and avoid the anchored rows, since $r_i$ sees only
its left mate and event $i$.

Indeed a top trace omitting $g_w$ cannot use a switch. With
a switch, any events have net gain at most zero by the extra
switch control, and the old exterior four-set would have to
contain every guard. Without a switch there must be events. If
there are $j\ge1$, at least $j-1$ pairs are empty among controls
indexed by selected events, leaving net gain at most one.
Hence the other three guards occur and all selected events have
endpoint $w$. Equality requires that every control indexed by
an **unselected** event is full. In particular $i$ is unselected
and its left mate is forbidden by any one selected event. Thus
$r_i$ occurs. This proves the top test. In the near-only variants
every top trace already contains $g_w$, so the same construction
still works. This deduction uses the checked control incidences
in [opposite.py](opposite.py) and the two-site theorem. It shows
why a restriction to original host neighbours can lose even a
two-point completion.

## 5. Finite controls

Run `python3 -B RamseyRelative/Shared/completion.py` from the
repository root. The [replay](completion.py) uses Python 3.10+
and the standard library. It repeats the abstract tuples of
[Split §5](../Alternating/Split.md#5-finite-control) and keeps
only those for which **both** missing pairs fail both the first
and the split tests. These are abstract inputs, without a
claim of simultaneous host realisability.

| Exterior order | Graphs | Tuples | Both fail | Near-only | Anchored works | With trims | Near-only still failing untrimmed | Outputs checked |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 96 | 6 | 0 | 0 | 0 | 0 | 0 |
| 4 | 23 | 4,652 | 648 | 0 | 12 | 12 | 0 | 36 |
| 5 | 376 | 313,750 | 9,560 | 120 | 4,160 | 4,280 | 120 | 5,460 |

The last column counts one actual seven-site output for each
different exterior, ordered anchor pair and unordered pair
of completing transversals reached after allowing trims. Each
output is checked directly for triangle-freeness, preservation
of the exterior and its independence cap.

The second array printed by the replay counts **oriented** inputs,
allowing either shore to be anchored. Columns after the order
count equal top trims, those admitting an independent $E$ meeting
$\mathcal Q$, path outputs over all such $E$ using $E-L$, cases
with a unique outside top transversal $L$, the latter passing the
$N_J(S)$ test, such successes with unequal trims, and successes
requiring more than one point of $S$.

| Order | Equal | With $E$ | Outputs | Unique | Neighbourhood | Unequal | Multiple points |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 0 | 0 | 12 | 0 | 0 | 0 |
| 4 | 0 | 0 | 0 | 432 | 0 | 0 | 0 |
| 5 | 240 | 240 | 720 | 5,280 | 240 | 0 | 0 |

All 120 near-only tuples at order five pass the path test in
both orientations. The replay checks each of the 720 path
outputs directly, counting different $E$ even if the resulting
middle rows coincide. It also checks the neighbourhood equivalence
for all eligible $S$ in the unique case and builds one output for
each success. These small inputs show no separate gain from
the neighbourhood test.

**A two-point example.** On $0,\dots,8$ take edges
$02,03,05,08,13,14,46,67,78$ and rows
$A=\{1,5,6\}, A'=\{2,4,7\}, D=\{5,8\}, D'=\{2,3\}$.
This abstract example has $b=5$. Both missing pairs fail the first
and split tests. There is just one top transversal $L=\{3,8\}$
outside the first shore and none outside the second. Here
$\mathcal Q=\{\{2,3,4,7\},\{1,5,6,8\}\}$. Taking $E=L$ meets
both traces but $E-L$ hits neither. Each singleton neighbourhood
from $L$ misses a trace, whereas $N_J(L)=\{0,1,7\}$ is independent
and meets both. The replay checks all these properties and the
resulting 16-vertex graph at cap six. This distinguishes the two
middle-row rules with the specified anchors and supplement.
Other repairs may also work.

For the 182- and 208-vertex hosts the script checks both signs
and both shore choices, for 16 outputs. It checks the row
conditions by the compressed exterior argument over 3,505
old-vertex and event choices in each top version, 2,605 in
each near version. Twelve missing-guard cases per top version
force the indicated witnesses. It constructs the outputs and
checks triangle-freeness and exterior equality directly. The
large independence bounds use §1 and the compressed check,
without enumerating all independent sets in the outputs.
