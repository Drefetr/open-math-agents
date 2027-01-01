# Choosing the return shore after the exterior is known

A replacement site can guarantee two returns from a record without
guaranteeing **any individual point**. Three disjoint ways to do
this per record suffice for all $M(2r)$ sites of a Ramsey template
on $r$ records. Two suffice with loss at most $r$ sites in total.
The choices of shore can depend on the selected exterior and can
differ across records.

On an unbounded family with an actual prescribed maximum and
separated records the net gain is exactly $M(2r)-4r$, optimal in
the return model below. Any installation requiring even one fixed
opened point per site has nonpositive gain, allowing arbitrary rows,
site graphs in the model and common exterior deletions.

## 1. Assign the template before choosing the returns

Use a four-clique-free host $G$ of safe cap $C$. Original safety
avoids triangles and bare edges. Open $r$ disjoint records of four
points, each partitioned into originally safe pairs $A_i,B_i$.
Write $W$ for the exterior. The paths $u_i,x_i,y_i,v_i$ in
[NominatedConflicts §4](NominatedConflicts.md#4-two-simultaneous-safe-shores-at-nearly-linear-size)
provide $A_i=\{u_i,y_i\}$ and $B_i=\{x_i,v_i\}$. Among different
records only pivot-pivot edges are possible, with all pivots in
one originally safe set. For independent pivots there are no
inter-record edges.

Let $t=2r$. Use any triangle-free template $Q$ with independence
number $t$ and a maximum independent set $L$. Pair up $L$, assigning
labels $l_i^0,l_i^1$ to record $i$. For $v\notin L$ let $D_v$
be its neighbours in $L$. For $v\in L$ set $D_v=\{v\}$. Say that
$v$ uses record $i$ if $D_v$ hits its pair. For any independent
site set $J$,
$$
         |J|\le \left|\bigcup_{v\in J} D_v\right|
             \le 2\,|\{i:\text{some }v\in J\text{ uses }i\}|.       \tag{1}
$$
Indeed the sites of $J-L$ can take along every label they miss,
including $J\cap L$. All uses are fixed in the original template
even if sites are dropped.

Delete $Z\subseteq W$ and $U\subseteq V(Q)$. Keep the remaining
induced graphs and join surviving sites to rows $R_v\subseteq W-Z$.
Require each row originally safe and adjacent rows disjoint.
Then the output is four-clique-free, all site edges are bare,
and old bare edges stay bare. A safe selection consists of an
independent $J$ and originally safe exterior $S$ passing each
selected row, meaning $S$ avoids its isolated vertices and takes
no whole row edge. These necessary pass tests suffice below.

**Local test for separated records.** Suppose distinct records
are anticomplete. For every site $v$ using $i$, require that every
originally safe $S\subseteq W-Z$ passing $R_v$ admits at least one
of $A_i,B_i$ together with $S$ in $G$. It suffices to check $|S|\le4$.
Indeed a failed shore has a forbidden clique involving that shore
and one or two points of $S$. Take these points for both failures.
Passes persist on restriction. For selected sites, choose a shore
independently for each used record. The choices coexist by separation
and (1) pays for $J$. Hence the cap is preserved and the order gain is
$$
                         |Q|-4r-|U|-|Z|.                            \tag{2}
$$
A fixed row test can be made before a common deletion by listing
these failed exterior sets together with their site, row conflicts
with their site, and common row points with both adjacent sites.
Cover all listed sets. Previously isolated contacts stay isolated
when retained, and any surviving whole row edge still enforces its
test. Thus a surviving pass also passed before the deletion.

**When pivots interact.** For the more general records above one
can delete all exterior tips of inter-record pivot edges as part of
$Z$. Or for each $S,J$ solve a Boolean system on the used records.
Forbid each individually unavailable shore and each pair of choices
whose two pivots form a triangle with a point of $S$. These are all
additional obstructions since all pivots together are safe and no
other inter-record edges exist. Satisfiability for every relevant
$S,J$ suffices. The four-point bound applies to the local test,
not to failure of this joint system.

## 2. Two or three independent sets per record

Here is a template-independent sufficient condition for separated
records, after any one preliminary deletion $Z$. For each record
find two or three pairwise disjoint independent sets of exterior
points, called tests. Missing **any one** of its tests must suffice
to admit a whole shore. Equivalently each test hits every originally
safe union of an exterior blocker for each shore. Use the one- or
two-point exterior parts of original forbidden cliques meeting that
shore within the shore plus the surviving exterior. A union containing
an original conflict needs no attention.

Assume tests from different records are disjoint and anticomplete.
One may relax this to disjointness across adjacent sites and
independence of each actual row union in the construction. No
anticompleteness between different tests of the same record is needed.

For record $i$ colour the subgraph of its users in $Q$. The nonlabel
users belong to two independent sets $X_0,X_1$, the neighbourhoods
of its two labels. Give $X_0$ colour zero, $X_1-X_0$ colour one,
and both labels colour two. This is proper. With only two tests
drop $l_i^1$ and give $l_i^0$ colour one. The drops for distinct
records are independent decisions. Put into each site's row one
test per used record, specified by that record's colouring.
These rows are independent and disjoint across site edges. A pass
therefore misses the relevant tests. By §1 the gain with a
triangle-free extremizer of order $M(t)$ is at least
$$
            M(2r)-4r-|Z|-\#\{\text{two-test records}\}.             \tag{3}
$$
At maximum order this forces the right side to be nonpositive.
At the scale $r=\Theta(C/\log C)$ this gives an order gain if the
tests exist with $|Z|=o(C^2/\log^3 C)$, by [Ramsey growth](RankLoss.md).

The third colour is needed locally exactly when $X_0\cap X_1$
is nonempty and there is an edge between the two exclusive parts.
Such an edge and a common user form a pentagon with the labels.
With no common user colour the two sides oppositely and put each
label opposite its users. With no exclusive edge the nonlabel users
are independent, so colour both labels alike. Thus for two tests
one can also pair labels to minimize the number of these pentagons
requiring a drop, counting each affected record once.

## 3. A full gain with no fixed single-point gain

Take $r$ disjoint paths $u_i,x_i,y_i,v_i$ with shores as in §1.
Add independent common sets $H_A,H_B$ each of size $M(t)$, complete
to each other. Make $H_A$ complete to all $A_i$ and $H_B$ complete
to all $B_i$. For each record add private exterior points $p_i,s_i,q_i$.

* Join $p_i,s_i$ to each other, both to all of $A_i$ and both to
  all of $H_B$.
* Join $q_i$ to all of $B_i$ and all of $H_A$.

Give every exterior point so far its own pendant leaf. Add no
other edges. The only triangles are $p_i s_i z$ with
$z\in A_i\cup H_B$, whose possible tips are independent.
In particular all path edges are bare. The path end pivots and
all leaves form an independent maximum of size half the order,
by the perfect bare matching of path ends to middle points and
exterior points to leaves. Thus each middle bare edge is an
original conflict with two different pivot owners. The records
are anticomplete across paths.

An originally safe exterior $S$ blocks $A_i$ precisely by hitting
$H_A$ or taking both $p_i,s_i$. It blocks $B_i$ precisely by
hitting $H_B$ or taking $q_i$. The common sets conflict with each
other. A point in $H_A$ conflicts with $q_i$ and a point in $H_B$
forms a triangle with $p_i,s_i$. Thus simultaneous failure is
exactly containment of $\{p_i,s_i,q_i\}$. That triple is itself
originally safe. There is no unconditional two-point return on
the record in its presence, since all four points are blocked.

The three singleton tests now give (3) with no deletion or site
loss. This attains the full $M(t)-2t$ gain. Every selected site
can individually leave **every** specific opened point unavailable
on some passing exterior. Indeed the singleton of either common
set passes every installed row, blocking its whole side.

For the upper bound allow arbitrary common exterior deletions and
any triangle-free site graph with originally safe rows disjoint
on edges. Require a return proof for every independent site set
and compatible exterior selection (safe together in the output)
by adding at least that many opened points to the exterior in $G$.
The empty exterior bounds independence by $t$ by the original
bare matching of the paths. Hence there are at most $M(t)$ sites,
so our gain is optimal in this model.

Suppose in addition each site must guarantee even **one** particular
opened point for every compatible exterior when selected alone.
If one common set is entirely deleted, the deletion already costs
$M(t)$. Otherwise fix a survivor of each common set. Each site
must exclude at least one of the two survivors, since each opened
point is blocked by the survivor on its own side. Even just
excluding its singleton requires the survivor in the row. Users of
either survivor are independent by row disjointness, so there
are at most $2t$ sites, paying only for the opening. This includes
the fixed requests of [SwitchTemplate](SwitchTemplate.md) and
allows different fixed points for different sites.

### Making deletion expensive on this opening

Before attaching the leaves, replace each private point by an
independent class of $b$ copies, with complete adjacency over old
edges. Attach a separate leaf to each copy. All arguments persist
with presence meaning a class is met. Indeed triangles and bare
edges lift exactly on the nonleaves, and no leaf affects their
support. Use the entire corresponding class as each independent
test. The gain and fixed-point upper bound are unchanged.

With all paths open, unconditionally releasing even one shore
per exterior selection on each of $h$ prescribed records costs
exactly $hb$ exterior deletions in the induced remainder. Erasing
one whole private class per such record suffices. If all three
classes survive on a record, a representative triple is originally
safe, but its first two points need a surviving tip to be safe
in the remainder. Any survivor of $H_B$ supplies that tip.
Thus the lower bound holds when $hb\le |H_B|$, or for arbitrary
$b$ on enlarging both common sets to at least $\max(M(t),rb)$,
which we do for this assertion. In fact after any deletion cheaper
than $hb$ some $H_B$ point remains and some prescribed record
retains all three classes. Its triple prohibits all four opened
points in that record. The same reasoning for $h=r$ prohibits
returning $2r$ points anywhere in the opening, by the path matching.
Taking $b\ge M(t)$ makes even one such unconditional release as
expensive as the entire site supply.

The control is below first-failure order. Its gain concerns a
prescribed opening and does not bound constructions using exterior
rank alone. The open issue is to force enough independent tests,
or more general passing rows of §1, in the separated records of
an actual first failure. For example a safe two-point simultaneous
blocker prevents three disjoint tests without deletion.

[Checks](adaptive_shores.py) verify the user colourings, mixed
record tests and actual selections on the control. The general
proof is on paper.
