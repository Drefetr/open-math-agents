# One support deletion across simultaneous returns

A tip that pays for many copies need not occur on **any** of
the paths used to charge the copies. We can check additional edges
of the same selection after seeing it. This gives a bounded-size
cover problem with a direct order payoff. In the opposite direction
there is a simultaneous packing for **every** label, including
support witnesses. Different labels can need different selections.

## 1. Data and resources

Let $G$ be four-clique-free of order $n$ and safe rank $C$.
Original safety excludes bare edges and triangles. Fix a nonempty
menu $I$ outside $l\ge1$ prescribed safe sets (banks) $R_i$.
They may overlap. Assume that for every bank and every nonempty
originally safe $Y\subseteq I$,
$$
  p_i(Y)=\min\{|U|:U\subseteq R_i,\ (R_i-U)\cup Y
                 \text{ originally safe}\}> k|Y|.                 \tag{1}
$$
Take positive integers $k,h,t$ satisfying
$$
                    k\ge 3lt+l(h+1).                              \tag{2}
$$
Choose an integer $a\ge0$. For **each** original safe $S$ and
nonempty $Y\subseteq I\cap S$ with $C-|S|<h|Y|$, mark any
at most $a$ edges of $G[S]$ for inspection. These choices can
depend on both sets. They stay fixed during the cover test.

At this row assign, in each bank, $k$ distinct starts per $y\in Y$,
all distinct within the bank. A start belongs to $R_i-S$ and
occurs with its owner in an original conflict in $R_i\cup Y$.
Indeed project every such conflict to one participating label and
one bank point outside $S$. For every $B\subseteq Y$ the neighbours
of $B$ hit all conflicts in $R_i\cup B$, so Hall applies by (1).
Fix any such assignments, even from arbitrary simultaneous projections.

A record at $y$ in bank $i$ takes one of its starts $p$ and an
original conflict contained in $P_i\cup(S-Y)$ containing
$p$, where $P_i$ denotes all assigned starts in that bank. Its
**terminals** are the conflict points outside $R_i$. There are
one or two, all in $S-Y$, since $R_i$ is safe. When there are
two they form an edge in $S$.

A certificate for $y$ takes $t$ records per bank on this **one**
row. Require distinct starts within each bank and disjoint terminal
sets throughout. For every terminal pair and every inspected edge
include one actual common neighbour as a support. Allow repeated
supports, including a start itself. The resources charged are

* one terminal token per terminal,
* one token per distinct support.

Outside $I$ each vertex has just one token for either use. In $I$
each vertex has one terminal token and $h+1$ alternative support
tokens. Allow all choices of one such token when using that support.
Supports are outside $S$, so this is unambiguous. No charge is made
for a start purely as a start. A certificate uses at most
$$
                         r=3lt+a
$$
tokens. The first conflicts, other bank points and inspected edge
ends are retained as evidence, without claiming disjointness there.

## 2. Why a surviving excess supplies a certificate

Put $s=|Y|$ and $d=C-|S|<hs$. Process each owner separately,
greedily filling its records in bank order, reserving all its
previous terminals. If an owner fails, assign it to the first
bank where it stops. Suppose $b>0$ owners fail at the same bank.
Collect their reserved terminals into $U$, of size at most $2ltb$.
For each failed owner discard at most $t-1$ designated starts
used in the failing bank. No other starts need be discarded.
Let $P$ consist of all unused starts of the failing owners at
this bank. Then
$$
                   |P|-|U|\ge(k-3lt)b .
$$
The set $P\cup(S-(Y\cup U))$ is originally safe. A conflict
must use a start and have all its terminals outside $U$, so it
was an available next record for that start's owner. Hence
$(k-3lt)b\le s+d<(h+1)s$. Summing over the $l$ possible failure
banks leaves at least one successful owner by (2).
If $S$ is intrinsically safe after deleting $Z$, every required
edge has a support outside $Z$. Even a deleted start is usable
in the counting proof, which restores in the original graph.

## 3. An order gain or disjoint certificates

**Adversarial choice.** On each row keep just **one** successful
owner and one set of records witnessing success. They can be
chosen to concentrate the resources as much as possible. Keep
all choices of supports and their tokens for those records.
The inspection edges can also be chosen after the records.
The proof only needs one such list per row, because the records
are valid in the original graph and support is needed only
on edges of $S$. The following conclusions hold even with
these restricted lists.

For any nonempty $D\subseteq I$ retain rows with $Y=S\cap D$.
Take any token cover $Q$ meeting all their certificates at owners
in $Y$. Then an order of at least
$$
                       \boxed{n+h|D|-|Q|}                          \tag{3}
$$
is attainable at cap at most $C$.

Delete each vertex outside $D$ with any token in $Q$. Delete a
vertex in $D$ only if **all** its support tokens are in $Q$.
Give each surviving member of $D$ another $h$ independent twins
with complete adjacency over surviving edges. Deletion costs one
per ordinary point and $h+1$ per copied point, at most $|Q|$.
The output has no four-clique. Any excess projects to an
intrinsically safe $S$ in the deletion graph, with $C-|S|<h|Y|$.
Its terminals lie outside $D$, and each support can be chosen
surviving with a free token. Section 2 now contradicts the cover.
In particular, for a proposed
physical deletion one may try to select records meeting a deleted terminal
or inspect an edge whose entire support was deleted. Both choices
contribute to the very same cover. Using all safe sets
matters because a maximal extension in the
original graph may have lost supports.

At maximum order, give each $y\in I$ the union of its certificate
lists over all rows. For any $D$ their joint cover number is at
least $h|D|$ by (3), using only the rows just specified. Consequently
if
$$
                         h\ge (2r-1)u
$$
for a positive integer $u$, one can choose **$u$ certificates per
label** all token-disjoint. Indeed duplicate each list $u$ times.
For any nonempty set of $j$ copies with distinct underlying labels
$D$, its cover number exceeds $(2r-1)(j-1)$. This is the matching
criterion used in [RainbowContacts](RainbowContacts.md), with
right sets of size at most $r$.

Here is a short proof of the criterion. Take a minimal unsaturable
family, match all but a root, and build an ordered list of candidate
sets. Each belongs to the root or an owner of an earlier blocking
matched set, avoids all earlier candidates and their blocking
matched sets, and meets at least one matched set. Among all such
matchings and lists minimize the sequence of blocker counts
lexicographically, padding by infinity. The root and the owners
of the $b$ distinct blockers together have a candidate avoiding the entire
recorded union, since it costs at most $(2r-1)b$ points
(each candidate shares a point with a blocker and there are at
most $b$ candidates). If blocked, append it. If free, assign it
to its owner. This either matches the root or removes a blocker
of an earlier candidate. Truncate after that candidate if it still
has a blocker, improving the sequence. If freed, assign it in turn
and repeat backwards. Replacements avoid all preceding candidates,
and the owner of a candidate came from strictly earlier or is the
root. Both outcomes contradict the choice.

The packing has globally distinct terminals and outside-menu
supports. A menu point may support up to $h+1$ certificates and
be a terminal once. Only the contents of an individual certificate
are asserted simultaneous. In particular if all banks lie in a
set of size $B$, at most $B$ certificates can use **any** support
there. All other terminal pairs have actual external tips even
though their starts already provide tips in the banks.

## 4. Ramsey scale and a separation

At a least failure of maximum order, apply
[CombiningGroups §2](CombiningGroups.md#2-a-sample-with-hereditary-payment-bounds)
with $g=\log C/\log\log C$, $k=\lfloor g^{1/8}\rfloor$.
For $l=t=\lfloor k^{1/4}\rfloor$, $h=\lfloor k/(3l)\rfloor$,
$a=lt$, take $u=\lfloor h/(2r-1)\rfloor$. All inequalities hold
for sufficiently large $C$. For any such list of maxima there is
one menu of size at least $C\exp(c\sqrt g/k)$ for some absolute
$c>0$. Thus $u=\Omega(k^{1/4})$ and only $o(|I|)$ certificates
can spend even one support inside the banks, of total union size
at most $lC$. This applies to arbitrary inspections, chosen before
the packing. No individual Ramsey jump is estimated.

For a finite separation use $m\ge2$ disjoint modules and one
shared edge $zb$. In each module take a label $x$, a private
leaf $v$ at $x$, and $2j$ paths $x,p_i,q_i$. Pair the $q_i$
by a matching and join all $q_i$ to $z$. There are no further
edges. The only triangles are the matched pairs with $z$.
The bank of all $p_i,v$ and $b$ has size $C=m(2j+1)+1$,
which is the cap by the disjoint bare pairs $xv,p_iq_i,zb$.
The menu of labels satisfies (1) for $k=2j$ exactly by its
bare contacts (the price is $(2j+1)|Y|$).

Fix $1\le h<j$ and $j$ large enough for (2) at $l=t=1$.
On any active row with $Y=S\cap I$ some chosen label's module
has a complete matched pair in $S$. Otherwise each chosen label
excludes all its $p_i$ and at least $j$ of its $q_i$ are absent,
giving deficit at least $j|Y|$. Inspect one such pair. Its only
support is $z$, so one token pays for every certificate. Deleting
$z$ and copying gives gain $hm-1$ with the bank still intact.
The inspected pair need not occur as a pair of terminals at all.
Every conflict from a bank start into the rest here is bare.

By contrast the original maximum of all labels, all $q_i$ and
$b$ sees all bonuses. Paying through selected points alone costs
at least $hm$ in lost weight, even if label classes can be
discarded. This example is below Ramsey order for large $m$ at
fixed $j$. The general question is whether some common cover
beats (3)'s budget in an actual failure. The packing is a barrier
to this method, not a proof of the comparison.

[Finite checks](support_certificates.py) test the row extraction,
token accounting and separation. The asymptotic argument is on paper.
