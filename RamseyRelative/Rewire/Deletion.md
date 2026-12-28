# A boundary deletion obstruction and a one-edge addition theorem

**The answer for deletions is negative.** There is a K₄-free host of
order 42 and safe cap 12 with the specified one-bare alternating root.
On **each** of the two prescribed signs, no subset of old edges
incident to the five boundary vertices can be deleted to allow
replacement of the root by two vertices. The new neighbourhoods are
arbitrary. The new vertices may be adjacent or nonadjacent.

For this same host **adding one link edge** works on either sign,
with the same two new neighbourhoods. Section 5 gives a sufficient
condition for one addition at every cap. It holds in particular
when all contacts from the four link vertices into the exterior are
bare. Section 6 distinguishes prescribed live routes from the
colourable example.

## 1. A smaller graph that must admit an extension

Use the [two-vertex test](../Alternating/Pair.md). Write
$C=b+1$, $K=H-v$, $E=N_K(p)$ and $Y=K-N_K[p]$. Assume $|E|=b$.
The set $E$ is independent by triangle-freeness. The graph $Y$
has independence number at most $b$ since each independent set
there can take $p$. Deletions in $K$ are allowed at $p$ or any
vertex of the link $W$. There are no other changes to old pairs.
In particular the graph on $P=V(K)\setminus(W\cup\{p\})$ stays
fixed. Put $K'$ for the graph after deletion and $Y'=K'[V(Y)]$,
using the **original** labels even if edges at $p$ were deleted.

**Necessary condition.** A repair requires $\alpha(Y')\le b$ and
an independent transversal of the independent $b$-sets in $Y'$.
Equivalently, $Y'$ must admit one extra vertex at cap $b$ keeping
all its adjacencies fixed. The rank bound follows by adding $p$.
For the hitting condition there are two cases.

* If $pg$ was deleted, take $N_{K'}(g)\cap V(Y)$. It is independent.
  A missed $b$-set could take both $p,g$, exceeding $C$.
* Otherwise let $S,T$ be the two new neighbourhoods in $K'$.
  They cannot both contain $p$. If the new vertices are adjacent,
  that gives a triangle. If they are nonadjacent then both miss
  all of $E$ by triangle-freeness, giving $b+2$ independent vertices.
  Suppose $S$ misses $p$. Then $S\cap V(Y)$ is independent and
  hits every independent $b$-set of $Y'$, since a missed one could
  take $p$ and the new vertex with neighbourhood $S$.

This lemma uses no marking or root condition beyond the stated
graph data. In the first case alone the hypothesis $|E|=b$ is
unnecessary. In the second case it suffices that a full independent
$b$-set remains in the neighbourhood of $p$.

**Exact cost of the necessary condition.** Let $D$ be the deletable
edges in $Y$ and $\mathcal T$ its independent $b$-sets before
deletion. For $S\subseteq V(Y)$ put $F_S=E(Y[S])$. The minimum
number of deletions in $Y$ needed for this smaller extension is
$$
 \min\{|F_S|: F_S\subseteq D,\quad S\cap T\ne\varnothing
      \ (T\in\mathcal T),\quad \alpha(Y-F_S)\le b\}.             \tag{1}
$$
An empty minimum is infinite. Indeed every feasible deletion for
a given $S$ must include $F_S$. Restoring other edges preserves
the cap and cannot spoil the transversal. Conversely every newly
independent set after deleting $F_S$ contains the endpoints of a
deleted edge, so automatically hits $S$. This is a lower bound for
the original problem even if many other old edges outside $Y$ are
deletable.

A short certificate of infinity uses
$$
 D_* = \{e\in D:\alpha(Y-e)\le b\}.
$$
Every cap-preserving deletion set is contained in $D_*$.
It suffices to show that **every independent set in $Y-D_*$
misses an original member of $\mathcal T$**. There is no need for
$Y-D_*$ itself to satisfy the cap. This relaxation makes all subsets
of $D_*$ accessible in a single test.

**Product rule.** This certificate persists on taking a disjoint
union with any triangle-free graph $L$ having independence number
$d$ and no independent transversal at $d$, provided no edge in $L$
is deletable. Increase $b$ by $d$. A candidate restricts to
independent sets in the two parts. Take a disjoint original maximum
in each and unite them. The test for an individual edge to belong
to $D_*$ is unchanged by additivity. In particular this works for
any number of separate copies of $K_2$.

## 2. A small certificate on the two signs

Define $F$ on labels $0,\ldots,20$ by the larger neighbours in
the following table. Use $W=\{0,1,2,3\}$, $R=\{0,1\}$,
$B=\{2,3\}$. The two cores are $F_R=F+03+12$ and $F_B=F+02+13$,
where two digits denote a link edge. Their common graph outside
$W$ is identical. In either core allow every deletion incident to $W$.

| Vertex | Larger neighbours in $F$ | Vertex | Larger neighbours in $F$ |
|---:|---|---:|---|
| 0 | 4,18,19 | 9 | 13,17,19,20 |
| 1 | 7,14,18,20 | 10 | 20 |
| 2 | 10,13,15,17 | 11 | 13,16,17,20 |
| 3 | 5,11,12 | 12 | 15,17,19 |
| 4 | 7,10,14 | 13 | 14 |
| 5 | 9,16 | 14 | 15 |
| 6 | 7,8,13,15 | 15 | 16,20 |
| 7 | 19 | 16 | 18 |
| 8 | 14,17,18,20 | 17–20 | none |

Both cores have independence number seven. The individually
cap-preserving deletions are exactly the following.

| Sign | $D_*$ |
|---|---|
| Red | $(0,3),(1,2),(0,4),(2,13),(2,15),(3,11),(3,12)$ |
| Blue | $(0,2),(1,3),(0,4),(1,20),(2,13)$ |

Each other edge among the sixteen at $W$ on that sign yields an
independent eight-set upon deletion. Here are the full transversal
checks at rank seven.

| Sign | Original independent sets | Original sevens | Independent in core minus $D_*$ | Hitting all original sevens |
|---|---:|---:|---:|---:|
| Red | 3,786 | 96 | 6,605 | 0 |
| Blue | 3,768 | 94 | 5,343 | 0 |

These finite claims use the following exact recurrence. For a graph
$J$ and remaining vertices $U$ start with the empty set when $U$ is
empty. Otherwise take the least $x\in U$. Use all independent sets
on $U-\{x\}$ and also $\{x\}\cup I$ for every independent $I$ on
$U-N_J[x]$. The two classes are disjoint and exhaustive. Apply this
to the original core, each single deletion and the graph with all
of $D_*$ removed. For the last column test every set of the third
count against every original seven-set until a disjoint one is found.
The [replay](resistant.py) implements the recurrence by choosing the
least **included** vertex or stopping. It needs no optimisation oracle.

## 3. Realising the certificate with a safe cap

Use $F$ and four separate edges $(21,22),(23,24),(25,26),(27,28)$.
Take eleven independent guards $E=\{29,\ldots,39\}$, $p=40$,
$v=41$. Join $p$ to $v$ and all guards, and $v$ to all of $W$.
Put all four cross edges on $W$. Use the red and blue matchings
of §2 with red spokes to $R$ and blue spokes to $B$.

Each guard sees a row of $F$ and one endpoint of each separate edge.
For word $w$ use endpoint $21+2j+\operatorname{bit}_j(w)$, with
$j=0,1,2,3$ counted from the least significant bit.

| Row | Neighbours in $F$ | Guards in order | Words in order |
|---:|---|---|---|
| 0 | 2,4,5,6,11,12,18 | 29,30,31 | 14,5,3 |
| 1 | 3,7,9,10,15,18 | 32 | 13 |
| 2 | 3,7,10,13,15,17,18 | 33 | 15 |
| 3 | 1,5,8,10,11,15,19 | 34,35 | 11,4 |
| 4 | 3,6,10,14,16,17,19 | 36,37 | 1,9 |
| 5 | 0,5,6,14,17,20 | 38,39 | 0,10 |

There are no other edges. The only triangles are $vrs$ with
$r\in R,s\in B$. Thus the graph is K₄-free, the signing is good,
and the remaining 179 edges outside the eight marked edges are bare.
The common exterior is $4,\ldots,39$. In particular both sides
have degree three at $v$.

**Safety check.** A safe set contains no bare edge and no triangle.
Through $p$ there is room for at most $1+7+4=12$ vertices since
$F$ has rank seven, and neither the guards nor $v$ can be used.
Off $p$, fix the set $U$ of chosen guards. Let $A(U)$ be the
union of their rows and $h(U)$ the number of bit positions varying
among their words, zero for the empty choice. Define
$$
 r(U)=\max_{I\text{ independent in }F,\ I\cap A(U)=\varnothing}
         (|I|-\mathbf1_{I\cap R\ne\varnothing,\ I\cap B\ne\varnothing}).
$$
The exact largest size for this choice is
$$
            1+|U|+4-h(U)+r(U).
$$
Only a varying bit forbids both endpoints of an edge. The indicator
charges the loss of $v$ precisely when both shores are used. The
4,288 independent sets of $F$ suffice to evaluate the 64 possible
row unions. Over the 2,048 guard choices the maximum at **each**
cardinality from zero through eleven is twelve. The choice
$E\cup\{v\}$ attains the cap. A second direct enumeration over
the entire host gives 1,489,080 safe sets, 4,195 of size twelve
and none larger.

## 4. Conclusion for every subset of boundary deletions

On either side $Y$ is the corresponding core of §2 together with
the four separate edges. Exactly those edges at $W$ in the core
are deletable inside $Y$. Apply §1 with $b=7+4=11$ and $|E|=11$.
The product certificate rules out the necessary condition, proving
the claim for every subset of the 38 boundary edges on that sign.

Equivalently, a deletion at $p$ alone already gives thirteen
independent vertices. Use $p$, its freed guard, a seven-set of
the original signed core missing that guard's row and the four
endpoints the guard misses. No subsequent deletion can destroy
this witness. With the edges at $p$ intact, a new neighbourhood
avoiding $p$ misses an original independent twelve-set consisting
of $p$, a disjoint seven-set and one disjoint endpoint on each
edge. Edits between $W$ and the guards cannot change this test.
Both new vertices are therefore forced through $p$ and the eleven
guards exclude their nonadjacent insertion.

In this example the obstruction is already visible among maxima
through $p$. Retaining *all* such tests matters. For instance an
original seven-set using two members of $W$ contributes, with
the four extra endpoints, a trace of size $C-3$ in $P$.

With only seven-sets using at most one link vertex, there are
57 tests per sign. They leave 125 red and 113 blue independent
transversals in the two relaxed cores. The 39 red and 37 blue
additional tests at exterior size $C-3$ remove all of them. These
counts concern the certificate, not the feasibility of extending
a surviving candidate to a full pair.

## 5. One addition can do what all deletions could not

Here is a cap-independent sufficient condition. Return to an
arbitrary one-bare alternating link in a prescribed terminal signing.
Write $A_w=N_K(w)\cap P$. The condition $|E|=b$ is no longer needed.
Every independent $C$-set of $K$ missing $p$ uses a missing cross pair.
Otherwise it can take $v$ safely, since $v$ sees only $p,W$,
its spokes into $W$ are marked and one shore is host-independent.
The retained matching permits at most two members of $W$.

Suppose the two missing pairs are $ac$ and $a'c'$, with $a,a'$ in
one shore. If $A_{a'}\cap A_{c'}=\varnothing$, add $a'c'$. Its
ends have no common neighbour anywhere in $K$, so the new graph
$K^+$ is triangle-free. Now every independent $C$-set missing $p$
contains **both** $a,c$. If there is a guard $g\in E$ adjacent
to $a$ and not $c$, use adjacent new vertices with neighbourhoods
$$
                 S=N_{K^+}(g)\setminus\{p\},\qquad T=\{p,c\}.
$$
Both are independent and disjoint. The set $T$ meets every
independent $C$-set. Any such set missing $S$ omits $a$, so it
contains $p$. Replace $p$ by $g$, which was absent and sees no
other member. This gives an independent $C$-set missing $p,a$,
a contradiction. This exchange proves that $S$ too is a star.
The argument also works with $a,c$ swapped. Thus it suffices to
have $E\cap(A_a\mathbin{\triangle} A_c)\ne\varnothing$.

**Corollary.** If both missing pairs on one sign have disjoint
endpoint rows, at most one addition on that sign always suffices.
In particular this holds on both signs if the link contacts into
$P$ are bare. To see this, the rows of every opposite-shore pair
are then disjoint, using triangle-freeness for the retained edges.
Any guard meeting the link therefore misses a whole shore. Keep
a missing pair containing one of its neighbours and add the other
pair, as above.

If no guard meets the link, choose $w$ on shore $U$ and write $V'$
for the other shore. Use two **nonadjacent** vertices with
neighbourhoods
$$
                  \{p\}\cup U,\qquad \{p\}\cup V'\cup A_w .
$$
They are independent and hit every independent $C$-set. A missed
independent $b$-set lies in $P$ and avoids $A_w$. It could take
$v,w$ safely, impossible. Indeed adding $w$ preserves side
independence, then $v$ has only the marked spoke to $w$ inside
the set. This gives the repair without any old edit.

On the 42-vertex host take $g=38$ and $a=0$. Add $13$ on red or
$12$ on blue. On both signs take the identical neighbourhoods
$$
 S=\{0,5,6,14,17,20,21,23,25,27\},\qquad T=\{p,2,3\}.
$$
Here $T$ has been enlarged by the other vertex of the opposite
shore. The replay checks both entire 43-vertex outputs directly.
They are triangle-free of independence twelve. The changed link
can also arise by a different good signing of the host. Use the
three chosen link edges and just the spoke to 0 on that sign.
Thus the example needs exactly one addition if old boundary
additions are permitted and deletions are free, for the prescribed
original signs. It is not an obstruction to choosing another signing.

### Allowing deletions as well as a link addition

The addition argument works even when $A_{a'}$ and $A_{c'}$
intersect, if the following trimming succeeds. Keep $A_a,A_c$
fixed and choose disjoint subrows of $A_{a'},A_{c'}$. Delete the
discarded contacts and add $a'c'$. Require each retained subrow
to hit all independent $b$-sets of the unchanged exterior and all
independent $(b-1)$-sets there avoiding its unmodified shore mate.
Also require $E\cap(A_a\mathbin{\triangle} A_c)\ne\varnothing$.

Indeed the edited graph is triangle-free. An independent set off
$p$ uses at most two link vertices, by the old matching. With
zero or one it has at most $b$ members by the top tests, and
with two from the same shore the near test gives the same bound.
The only other possibility uses $a,c$ and is unchanged, so has
size at most $C$. An overflow through $p$ would give a $C$-set
off $p$ using $a,c$ and avoiding $E$. That set could already take
$p$ before editing. Thus the cap and the forced pair both hold
and the same two stars work.

The [partition criterion](../Alternating/Split.md#2-exact-partition-criterion)
tests precisely whether such subrows exist. A successful partition
costs one deletion per common point in addition to the link edge.
For a single common point, this gives a one-deletion **plus**
one-addition test. Failure of this trimming requires private demands
at both endpoints and hence opposite-sign exterior witnesses as in
[Split §3](../Alternating/Split.md#3-where-the-two-signs-must-differ).
This is a different edit budget from the deletion-only question.

## 6. What transfers to live deletion

**Large colourable examples.** The obstruction survives the
[high-degree construction](../Blockage/Lift.md#4-large-order-relative-to-the-cap)
at all eleven guards. The proof there uses independent guards with
bare contacts, and the same full-coverage inequality applies here.
The resulting $Y$ is a disjoint union of the original $Y$ and the
extra blocked parts, so §1 still applies to arbitrary boundary
deletions. Every vertex of the original $Y$ sees some original guard
by the six rows and the binary words. Thus the minimum side degree
off $v$ tends to infinity. With a fixed blocked triangle-free part
of order $h$ and rank $d$, $m$ copies per guard,
$q=\lfloor m/(4d)\rfloor$ such parts and $t=m-1-qd$ binary edges
per guard, the parameters become
$$
 C'=12+11(m-1),\qquad N'=42+11(m-1+2t+qh).
$$
The limiting ratio is $5/2+h/(4d)$ and can be made arbitrarily
large. As in the cited proof this is a size and degree statement
without any extremality assumption.

The counterexample itself is colourable. Here is the precise
consequence for genuine positive live routes with specified terminal
signings. Fix the route length $s>0$ and quantify over all orders
and caps as in [the live reduction](../Blockage/Lift.md#3-reduction-for-genuine-live-routes).
The following universal statements are equivalent.

1. One terminal side always admits a single new vertex at the same
   cap with all old adjacencies fixed.
2. In the presence of the specified one-bare alternating root,
   one terminal side admits the two replacements allowing at most
   one boundary deletion.
3. The same assertion holds allowing *any* subset of boundary
   deletions.

The forward implications use the old root as one replacement
and then inclusion of edit budgets. To prove the converse, suppose
1 fails on a host $D$ of safe cap $d$. Both retained sides at $d$
are blocked, meaning that no independent set hits all independent
$d$-sets. Apply [the one-part substitution](../Blockage/Lift.md#2-an-explicit-construction-for-one-arbitrary-part)
at any guard of the 42-vertex host, with the **entire** host $D$
as the inserted part. Use $m$ copies of the guard and $m-1-d$
further binary edges, with the contacts of that construction.
The bare connecting edges and its full-coverage inequality give
safe cap $12+m-1$, attained by $v$ and the enlarged set of guards.
The same live route is available inside $D$, with no new marked
witness outside it. Keep the specified signing there and the
alternating one on the base.

Now $Y$ on each sign is exactly the disjoint union of the
corresponding signed core, the four original edges, the new binary
edges and the retained side of $D$. Deleting the closed neighbourhood
of $p$ removed every guard and all their connecting edges. Only
the original core admits deletions within $Y$. Its certificate
persists by §1 at rank $7+4+(m-1-d)+d=11+m-1$, the new guard count.
This contradicts 3. In particular the construction needs no
assumption that a boundary deletion on the larger graph projects
to a successful edit on the smaller one.

This equivalence supplies no example with positive live debt by
itself. Neither it nor the finite example claims extremality at
$M_3(C)$, a failure of unrestricted gluing, or a failure of the
Ramsey-relative comparison. It does not address hosts containing a
K₄. The transferable obstruction concerns deletion-only rewiring
of a prescribed pair of signs.

## Reproduction

Run `python3 -B RamseyRelative/Rewire/resistant.py` from the repository
root with Python 3.10 or later. It uses only the standard library.
The core was found by heuristic search for triangle-free graphs with
a common cover by guard rows and no independent transversal even
after relaxing the individually affordable edges. The check depends
only on the displayed graph. It includes the smaller core calculation,
the guard recurrence and a separate enumeration of safe sets, explicit
overflow witnesses, the addition outputs and the alternate signings.
These are mathematical proofs with finite computation, without Lean
kernel verification.
