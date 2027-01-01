# A fixed independent family through every smaller-cap comparison

The [diamond packing](JointProtection.md) allowed the exterior tip to
change after each deletion. Here fix the owners **before** the
deletion. Compare their insertion cost in both directions, using
the newly obtained intrinsic maximum as the source of blocks in
the reverse direction. A bare contact cannot explain the resulting
charge. Even a triangle with a freely chosen nomination is insufficient.

## 1. Result

Work at the least failing safe cap $C$ with a four-clique-free
graph $G$ of order $n>M(C)$, where $M(i)$ is maximum triangle-free
order at independence number at most $i$. Original safety excludes
triangles and bare edges of $G$. Fix any maximum $S$, and any
region of order at least $\epsilon n$ for fixed $\epsilon>0$.
Write $l=\log C$, $t=\log l$. For sufficiently large $C$ there
is a constant $A>1$ depending only on $\epsilon$ such that, with
$$
 H=C/t^A,\qquad j=\lfloor H\rfloor,\qquad b=M(j),
$$
one of the following holds.

* **Payment after both deficits.** There are disjoint safe $V,E$
  and $Y\subseteq V$ with
  $c_E(Y)> |Y|+d_V+d_E+H$, where $d_F=C-|F|$ and $c_F(Y)$ is
  the fewest omissions from $F$ allowing the insertion of $Y$.
* **Simultaneous obstruction.** In the region outside $S$ there
  is an independent $J$ of size $\Theta(Ct/l)$ with the properties
  below. The same $J$ works for every allowed common deletion.
  The asymptotic input for choosing it is [PacketOwners](PacketOwners.md),
  including the Davies et al. independence preprint used there.

Delete any $Z\subseteq V(G)-(S\cup J)$ of size at most $b/4$.
Optionally forbid up to $j$ points of $S$ from the records. Take
**any** intrinsic maximum $T$ outside $Z\cup S\cup J$. For any
$I\subseteq J$ with $|I|\ge |J|/2$ we obtain $\Omega(C)$ paths
$$
                         s',s,y,z\quad\text{in }G[N(x)]
                         \qquad (x\in I)                           \tag{1}
$$
where $s',s\in S$ and $y,z\in T$. The pairs $yz$ are disjoint
across the entire family. The pairs $s's$ are disjoint within each
owner. Moreover:

1. The spine $sy$ has **two distinct tips on the same side**,
   both in $S$ or both in $T$, in addition to $x$. These two
   tips are nonadjacent to $x$.
2. The edge $yz$ has a tip $w$ outside $Z\cup S\cup J\cup T$,
   also nonadjacent to $x$.
3. The path need not be induced. The additional witnesses in this
   single comparison can repeat. All required vertices avoid the
   forbidden points.

There is also a packing with **no repetitions outside $S\cup J$**
in §5. At least half the owners then each have $\Omega(l/t)$
disjoint pairs $s's$, **each** supporting
$\Omega(b/(Ct))$ records of (1) with the same $x,s',s$.
Here the comparison sides can vary. In particular the records
for a single owner include $\Omega(C/t^{2A+2})$ disjoint
exterior pairs $yz$, each supported even without the owners.
This uses $b=\Theta(C^2/(l t^{2A}))$ by
[Ramsey growth](RankLoss.md). The same individual conclusion
holds for all but $\epsilon n$ outsiders by taking the bad
vertices as the region.

## 2. A price with owner-specific exclusions

We give a finite variant of
[JointProtection §§2–3](JointProtection.md#2-charging-a-point-once).
Use disjoint safe sides $T,S,R$ in this order, with $T$ supplying
blocks and $S$ supplying the price to protect. Suppose no payment
as above exists. Put $D=H+d_T+d_S+d_R$. Clean both sides as in
that proof, losing at most $4D$ points each, and allow further
exclusions. Write $T',S'$ for the survivors and $g=|S-S'|$.
Every remaining point with blockers on the opposite side can
nominate a common point of all its blockers.

Let independent $I$ lie outside the three sets. Assign $m$ disjoint
blocks on $T'$ to their owners $x\in I$, writing $B_x$ for the
union at $x$. For each $x$ allow a separate exclusion
$E_x\subseteq S'$. Put $L_x$ equal to the union of the blockers
of $x$ wholly on $S'-E_x$. In particular
$L_x\subseteq N(x)\cap S'$. Given $X\subseteq I$ put
$$
 B=\bigcup_{x\in X}B_x,\qquad L=\bigcup_{x\in X} L_x,
 \qquad Q=L\cap N_P(B),
$$
where $P$ is any completed nomination graph, chosen even after $X$.
With $m_X$ the number of blocks of these owners, one has
$$
 m_X\le55\left(3D+2g+|Q|+\sum_{x\in X}|E_x|\right).                \tag{2}
$$
Indeed protect $K=L-Q$ in that proof. Restoring $K$ still
uses exactly the same refund argument since no nomination
joins $K$ to $B$. The sole price change is that after setting
aside $Z_0\subseteq S'$ one has
$$
 c_{K-Z_0}(X)\ge c_S(X)-g-|Q|-|Z_0|-\sum_{x\in X}|E_x|.
$$
To see this, also pay for the union of the $E_x$ and the other
listed omissions. Every remaining blocker is on $K-Z_0$, since
independence excludes a conflict using two owners. Thus every
application of the refund estimate has its constant increased
by at most the last sum. The three applications with factors
$1,9,45$ give (2).

## 3. Only forced nominations need a self-incidence

Use $P_+$ containing all possible nominations, at most $4C$ edges.
Use $P_2$ containing only the nominations forced by at least two
different blockers at the nominating point. Such blockers must be
pairs and share exactly their centre. A sole bare blocker is
not included. For $s\in S'$ put
$$
 A_s=\{x:s\in N_{P_+}(B_x)\},\qquad R_s=\{x:s\in L_x\}.
$$
Write $a=\sum |A_s|\le4C$, $r=\sum |R_s|$ and let $f$ count
pairs $(x,s)$ with $s\in L_x\cap N_{P_2}(B_x)$.

Sample owners independently at probability $p$. Make all forced
nominations. At a sole pair blocker on the opposite side, choose
an endpoint outside the opposite live set ($L$ or $B$) whenever
possible. At a sole bare blocker take its point. Then every
charge at $s\in Q$ either uses a sampled pair counted by $f$,
or has **distinct** sampled owners in $A_s,R_s$.

Indeed a bare contact could not see the same owner at both ends.
A charged nomination from a point of $B_x$ with just one pair
blocker must have both endpoints in $L$. They cannot both be
neighbours of $x$, by four-clique exclusion. For each such nominator in $B_x$,
prefer an endpoint outside $N(x)$ when both are live. This is possible since the block containing
the nominator has a unique assigned owner. In the reverse
direction, a charged nomination from $s$ with just one pair
blocker requires both endpoints in $B$. Both are possible
targets. If a single owner supplied both and were in $R_s$,
it would see a triangle, again impossible. Thus the distinct
owners exist here too.

Consequently, for any integer $h\ge1$,
$$
 \boxed{\quad
 \frac{m}{55}\le 2^h(3D+2g)+\sum_{x\in I}|E_x|+f
         +\frac{a}{h}\left(6+\log_2(1+r/a)\right).\quad}           \tag{3}
$$
The last term is zero for $a=0$. Indeed the expected charge from
distinct owners at $s$ is bounded by
$\min(1,p|A_s|)\min(1,p|R_s|)$, using the two individual union
bounds, the ordered-pair union bound and one. The self term is
at most $pf$ in total. Divide (2) in expectation by $55p$
and average over $p=2^{-i}$ for $0\le i<h$, using the dyadic
sum of [JointProtection §3](JointProtection.md#3-sampling-whole-owners).
The envelope $P_+$ is fixed throughout, even though the actual
choices need not agree across trials.

## 4. Reversing the comparison

Remove from the region those points with more than $K l$ contacts
to $S$. At most $C^2/(Kl)$ are removed, so for sufficiently
large fixed $K$ there is still a positive fraction outside $S$.
Apply PacketOwners to $S$ there. It gives $|J|=\Theta(Ct/l)$
and for every $I$ of size at least $|J|/2$,
$$
            c_S(I)\ge \alpha C,\qquad
            \sum_{x\in J}|N(x)\cap S|=O(Ct)                       \tag{4}
$$
for a fixed $\alpha>0$. This is the only choice of $J$.

For the deletion in §1 take $T$ as specified and $R$ intrinsically
maximum after further removing $T$. Both deficits are less than
$j$: fewer than $b$ points were removed even for $R$, and
$n-M(j)>M(C-j)$ by disjoint union and $n>M(C)$. A violation
would give a smaller-cap counterexample on that very remainder.

Insert $I$ into $T$ at minimum cost and compare the resulting
safe set with $S$. Absence of the payment gives
$c_T(I)\ge c_S(I)-H-d_T$. Clean $T,S$ and set aside the
forbidden base points in $S$. Now $D=O(H)$ and $g=O(H)$.
Even on $T'$ the price of $I$ is at least $\alpha C-O(H)$.
Take any maximal disjoint collection of blockers of $I$ on
$T'$ and assign each to one actual owner. Their union is a
cover of size at most twice the number of blocks. Thus the
collection has size $m_0\ge\alpha C/3$ eventually.

For each $x\in I$ greedily match one of its unused blocks to
a disjoint-from-earlier-pairs blocker of $x$ on $S'$ such that
$P_2$ joins the two blocks. Continue until impossible. Blocks
on $S'$ are required disjoint only **at the same owner**. Let
$q$ be the total matched count. In (3) use only the remaining
$m=m_0-q$ blocks and take $E_x$ to be all base points used at
$x$. Then $\sum|E_x|\le2q$ and $f=0$ by maximality. Also
$r=O(Ct)$ by (4). Choose $h=\lceil K_1\log_2 t\rceil$ with
$K_1$ large enough that the last term in (3) is at most
$\alpha C/1000$, using $a\le4C$ and monotonicity in $a$.
Choose $A>K_1+1$, so $2^h(3D+2g)=o(C)$. It follows that
$q=\Omega(C)$. Constants are independent of the deletion,
the sides obtained after it, and the choice of $I$.

Neither matched block can be a bare singleton: the connecting
edge would give a tip to its bare contact to $x$. Thus each
match is (1). The two witnesses of the forced nomination are
different points in the target side. Neither can see $x$ by
four-clique exclusion. Finally $yz$ is an edge in the intrinsically
safe $T$. It must have a tip in that remainder, necessarily
outside $T$ since $T$ has no triangle. This proves §1. Notice
that replacing intrinsic safety by frozen safety at this last
step could use $x$ itself as the only tip.

## 5. Making the external witnesses disjoint

Start with a common veto of at most $b/8$ points outside $S\cup J$
and the same optional forbidden base points as in §1. Put
$P_0=\sum_{x\in J}|N(x)\cap S|$. Use
$$
                 r_0=\left\lfloor b/(80P_0)\right\rfloor
                         =\Omega(b/(Ct)).
$$
Process the $P_0$ ordered choices $(x,s)$ once each. For each,
try to reserve $r_0$ records of (1), including their additional
witnesses. All vertices outside $S\cup J$ must be fresh and
avoid the veto. A record may be taken from **any** comparison
of §1 with these owners and base exclusions. Keep even partial
reservations when an attempt stalls. The outside charge is at
most five per record ($y,z,w$ and at most two further tips).
The veto plus all charged points therefore costs at most $b/4$.

Take $T$ after this entire deletion. Every record supplied in §4
now uses a successful $(x,s)$: a failed attempt could have taken
it at the time of stalling. For any such success we may use the
same $s'$ from this final match in **all** of its earlier records.
Indeed $xs',ss'$ are fixed original edges, and $s'$ cannot be
an extra tip of $sy$ as it sees $x$. The comparison sides used
earlier exclude $S$ from their exterior. Only the path and the
specified triangles are claimed after this substitution, not a
renewed nomination in the earlier trimmed lists.

For each owner take a maximum matching of base pairs $s's$
with at least one successful choice of $s$ in the pair, always
requiring both ends adjacent to $x$ and outside the base veto.
Any half of the owners has total matching size $\Omega(C)$
by the final comparison. Thus at least half have matching size
$\Omega(C/|J|)=\Omega(l/t)$ (apply the bound to the smallest
$\lceil |J|/2\rceil$ sizes). Keep one successful choice per
matched pair and its full list. The exterior reservations remain
pairwise disjoint across all owners and lists. The entire packing
has $\Omega(b/t)$ records.

## 6. What this test can and cannot settle

A concrete sufficient test for payment is now available at a
prescribed maximum. If in a positive-density region every owner
has too few disjoint base pairs supporting these repeated paths,
the nonpayment assumption fails. This applies even if the owner
has many bare neighbours or many triangles whose exterior edge
loses all tips on excluding the owners. The test also allows the
common veto of §5. All comparisons are in one original graph.

No argument here excludes the simultaneous packing at Ramsey
order. In particular the exterior records from different
comparisons need not form a safe union, and a payment after
deficits still needs a cap-preserving construction. See
[finite checks](fixed_owners.py) for the adaptive nominations,
block matching and repeated reservations.
