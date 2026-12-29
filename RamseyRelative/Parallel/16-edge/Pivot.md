# One centre, four free rows and a residual split

Use the notation of the [main test](README.md). All conclusions
are on one fixed signing. We keep both anchor rows unchanged and
delete just $xv$.

**Theorem.** Under the four independent-outside blockages, on each
anchor shore there exists a sign on which **both** orders admit
$Y,T,U,W$ passing every test avoiding $v$, including the entire lower
rank. More precisely, for each of the four links, on at least one
sign it provides a choice in §2 below. One may set $T$ empty at this
stage. These are at least four of the eight ordered cases. The signs
for different shores need not coincide. No saturation, outside
bipartite transversals or assumptions on $E$ are needed.

This theorem leaves the completion by $V$ open. Section 3 allows
the other rows to change together in response to that requirement.
It gives a sufficient condition for a full solution and an exact
description within a specified class of rows.

## 1. One centre compresses the requirements to two ranks

Fix $q\in Z$, put $R=P-N[q]$ in the chosen exterior, and use
$$
          U=N(q),\qquad W=\{q\}\cup W_0,\qquad Y=\{q\}\cup Y_0 .
$$
The exact triangle requirements are independent $W_0,Y_0,T,V$
in $J[R]$ with
$$
 Y_0\subseteq Z,\qquad V\cap A'=\varnothing,\qquad
 W_0\cap(V\cup T)=Y_0\cap T=\varnothing .
$$
Here $V$ can overlap $Y_0,T,A$ and $W_0$ can overlap $Y_0$.
The exact remaining requirements are

| Traces | Required hit |
|---|---|
| All tops | $Y_0\cup W_0$ |
| Tops missing $q$ | $Y_0\cup V$ |
| All tops and all nears missing $A$ | $V\cup T$ |

In the last row every top is tested, regardless of $A$.

**Proof.** The closed neighbourhood $N[q]$ is contained in both
$K=U\cup W$ and $Y\cup U$, so each hits all tops. A near missing
$K$ and either anchor gains $q$ to a top missing that anchor.
A lower in $Z$ missing $K$ gains $q$ to a near outside both anchors.
Thus the only unsettled tests away from $v$ are $yw$ and $yuw$.

On tops omitting $q$, the first line is exactly $yw$. A top using
$q$ yields on deleting $q$ a near missing $N[q]$, so $yuw$ forces
the first line on those tops too. Conversely, any near missed by
$Y\cup K$ gains $q$ to a top contradicting that line. The other
two lines are precisely $yv$ and the combination of $vt,xvt$,
since $xv$ is covered by $A$. This proves equivalence. In particular
the first line, **with the centre removed**, is both necessary
and sufficient away from $v$ after the triangle requirements.

## 2. Obtaining the first line from the ambient graph

Suppose $L$ is any independent top transversal off $A$ and
$q\in L-A'$. Then $q\in Z$ and one can use
$$
          Y_0=L-(A'\cup\{q\}),\qquad W_0=A'-N(q).
$$
Indeed tops meeting $L$ away from $q$ have a hit in $Y_0\cup W_0$
by independence of $L$. Tops through $q$ meet $A'$ and cannot
meet $N(q)$. This proves the first line. In particular $L=D'$
qualifies whenever $D'-A'\ne\varnothing$. Interchanging $A,A'$
does not affect any test away from $v$.

**Existence on the actual two signs.** Fix a link $c'$ on the
opposite shore. Suppose on both signs its row is contained in
the anchor union. On either sign $s$, the row is then contained
in the row of the anchor on the missing edge from $c'$, since the
retained partner has a disjoint row. Every contact in the row is
marked by its triangle on this missing link edge. Hence $c'$ has
no bare exterior contacts. Its two signed rows are disjoint and
each lies in an ambient common neighbourhood of two adjacent
vertices. Each is therefore independent even in the ambient graph.

Fix one sign $s$, writing $a'$ for the missing partner of $c'$
there and $a$ for the missing partner on the other sign. From
the opposite row at $c'$ take **only** points $j$ adjacent in the
host to some point $i$ in the sign-$s$ row at $c'$. These points
form an independent set in $J$ by the preceding paragraph.
Each $j$ sees $a$ on the opposite sign by containment on that sign.
It cannot see $a'$ at all, since otherwise $a',c',i,j$ form a K₄.
Thus this set is outside both sign-$s$ anchor rows.

It hits every sign-$s$ top. Otherwise adjoin the root and $c'$ to
a missed top. There is no bare conflict, and the only possible
triangle uses $c'$ and two top points. Those two must see $c'$
on different signs, since each of its two rows is ambient-independent.
The opposite endpoint would then be one of the selected $j$.
This contradicts the safe cap. We have obtained a forbidden
independent outside transversal, proving the claim for each link.
Only the newly identified subset of contacts was used across
signs, never an independent trace of the other sign.

## 3. Splitting the remaining contacts

For a centre supplied by §2, keep $Y_0$ there. One has a full
solution if there is an independent $V\subseteq R-A'$ meeting
every top that avoids $Y$, and an independent $T$ off
$N[q]\cup Y_0\cup W_0$ hitting the tops missed by $V$ and nears
missed by $A\cup V$. This is exact for the specified rows.

There is a stronger exact test allowing $W_0$ to shrink. Let
$H=A'-N(q)$. Choose $V$ as just specified and an independent
$T_*\subseteq R-(A'\cup Y_0)$. Put
$$
  G=H-N(T_*),\qquad
  W_0=H-S,\qquad T=T_*\cup S,\qquad S\subseteq G,
$$
where $N(T_*)$ denotes the union of the open neighbourhoods.
Solve the following simultaneous finite requirements.

* For every top missing $Y_0$ whose $H$ contacts all belong
  to $G$, leave at least one such contact outside $S$.
* For every top missing $V\cup T_*$ and every near missing
  $A\cup V\cup T_*$, put at least one of its $G$ contacts in $S$.

These are the first and third lines of §1 after the second
has passed. Conversely, when $W_0$ may be any subset of $H$,
every unused point of $H$ outside $T$ can be restored to $W_0$,
since $V$ avoids $A'$ and $H$ is independent. Thus this is exact
for $U,Y$ fixed as here and $W_0\subseteq H$, with no restriction
on $V,T$ beyond the graph tests. It does not assume an old hit
survives a transfer. An empty required intersection fails.

**An immediate full repair.** In §2 take $L=D'$.
If $q\notin N[D]$, put $V=D$. For $T$ it suffices to take
$$
             E-(K\cup Y)
$$
if this hits all nears avoiding $A\cup D$. In particular, when
$A\cup D$ hits all nears, failure requires
$D'-A'\subseteq N[D]$. This applies with either ordering, with
no restriction on the overlap of shore mates. A failure in the
general case for a $q\notin N[D]$ requires some near missing
$A\cup D$ with **all** its nonempty $E$ contacts in $K\cup Y$.

For arbitrary $q$ from this choice of $L$, put $V=D-N[q]$.
A top missed by $Y\cup V$ must meet $D$ solely in neighbours
of $q$ and $D'$ solely in $A'$. This is a useful first test
before splitting. Other $V$ are allowed by the exact test.

**A second neighbourhood.** A full solution also follows if
there is $r\in A'-A$ at distance at least three from $q$ in $J$
and **every top containing $r$ meets $Y_0$**. In particular $r$
may be on no top. Put
$$
       V=N(r),\qquad T=\{r\},\qquad W_0=H-\{r\}.
$$
Distance separates the closed neighbourhoods. Since $r\in A'$,
its neighbours avoid $A'$ and therefore $W_0$. The first line
of §1 survives the removal of $r$ by hypothesis. A top missing
$V$ must contain $r$, so the second line holds too. Any near
avoiding $A$ and $N[r]$ gains $r$ off $A$, impossible. This pays
the third line, without a hypothesis on $E$.

The same proof allows $r$ anywhere off $A\cup Y$ at distance
at least three from $q$ with $N(r)\cap A'=\varnothing$ and the
same condition on tops containing $r$. A label on no top can
always be removed from $Y_0$ first. Conversely, if $q\in Z$
has $N(q)\cap A'=\varnothing$, the first line holds already with
$Y_0=\varnothing$, $W_0=A'$, without any $L$.

In particular, for every ordered anchor pair and **every**
independent top transversal $L$ off $A$, define
$$
  L_*=(L-A')\cup(Z-N(A')),\qquad
  F=\{r\in P-(A\cup N(A')):\text{no top contains }r\}.
$$
Failure of the full edit requires **every point of $F$ to be at
distance at most two from every point of $L_*$**. Both sets are
given by original data when $L=D'$.

This handles the whole [separation family](Separation.md) in
all eight orders even though $T$ cannot be emptied there.
In the notation of that proof take $A'=L_i^s$ and choose $q$
in the $F$ pool of the link with row $D'$. It has no other link
contact. Choose $r$ among the unguarded, nondistinguished $S_i$
points. These are in no top and have no contact to the mate.
The prescribed exterior degrees are bounded and the added
maximum degree is $O(h^3)$, so at most $O(h^6)$ points are
within distance two of $q$. The pool has order $\Theta(h^{20})$.
Thus the singleton $T=\{r\}$ is feasible. Together with the lower
bound this gives **exact minimum $|T|=1$ simultaneously in all eight
cases**, with the other four free rows allowed to vary.

## 4. Two centres at shorter distances

Here are alternatives to the distance-three construction of
[README §3](README.md). Start with independent $V_0$ off $A'$
hitting all tops and independent $T_0$ hitting all nears missed
by $A\cup V_0$. The pair $D,E$ qualifies. Put
$Q=Z-N[V_0\cup T_0]$ and keep $V=V_0,T=T_0$ throughout.
No outside hypothesis is used in this section.

**Adjacent $q,s\in Q$.** Set $U=N(q), W=N(s)$. The exact remaining
test is an independent $Y\subseteq Z-T$ hitting every top containing
either $q$ or $s$. Indeed a top misses $N(q)$ exactly when it
contains $q$, and similarly at $s$. The union $K$ contains $N[q]$
and so pays tops and lower traces. A near missed by $K$ extends
separately by $q$ and by $s$ to two tops. Thus it meets each of
$A,A',Y$ since each is independent and would have to contain
both adjacent vertices otherwise. In particular a failure for
all choices forces **every nonisolated vertex of $J[Q]$ to lie
in a top**, since if $q$ lies in none one can take $Y=\{s\}$.

**Nonadjacent distinct $q,s\in Q$.** Take $Y=\{q,s\}$ and first
try $U=N(q), W=N(s)$. Failure is equivalent to joint occurrence
of both centres in at least one of the following sets.

* A top.
* A near missing $A$ or missing $A'$.
* A lower trace in $Z$.

Indeed any such set containing both misses $K$. Conversely one
missing $K$ but omitting either centre could gain it, a contradiction
to the corresponding upper bound. The $yuw$ test holds since a
near missing $Y\cup K$ gains both. The other tests are immediate.

Next use the always independent rows
$$
         U=\{s\}\cup(N(q)-N(s)),\qquad W=N(s).
$$
The only remaining obstruction is a top $I$ avoiding $Y$ with
$I\cap N(q)\subseteq N(s)$. In fact $K$ contains $N[s]$, paying
the lower and anchor-near tests, and $Y\cup K$ contains both closed
neighbourhoods. Only $yu$ remains. Any such top has a point in
$N(q)\cap N(s)$ by maximality, and at least two points in $N(s)$
by replacing those neighbours by both centres. Reverse the centres
for another necessary obstruction. These two open-neighbourhood
tests can also use $Y$ enlarged by any compatible additional
outside labels, provided $Y$ still avoids $T$.

Consequently universal failure forces **all** the preceding
pair conditions for every admissible $(V_0,T_0)$ on every order.
In particular any two nonadjacent points in $Q$ have a common
neighbour lying on a top, and must occur together in a trace
of the listed kind. No claim is made that $Q$ is a clique.

## 5. Finite controls

[pivot.py](pivot.py) checks the path counterexample, the distance
conditions and the reduced tests on the small abstract exteriors
specified in the script. The inputs are all labelled triangle-free
graphs with independence number below the cap, of orders 3–6 for
$C=4$ and 3–5 for $C=5$, with the additional requirement of a
nonempty top list at $C=5$ and order 5. Every ordered independent
anchor pair with the two original guarantees is considered.
The script checks all triangle-compatible assignments in §1 and
compares the split against allowing unused contacts. For the
singleton check it uses $r\in A'-A$. It takes one representative
pair of initial rows per domain $Q$ for §4. It uses the site sets
regenerated from the edges in [check.py](check.py). The cross-sign argument of §2
is a paper proof on genuine hosts. The finite enumerations do not
verify that part and are not a search for an asymptotic host.
