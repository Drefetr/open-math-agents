# 120 supplement VII · Continuing through private pins

**Paper theorem.** For a pair of full signings minimizing disagreements on $D$, every disputed edge must pass the following test at **each** end. In the two actual links, identify the agreeing spoke positions and just the one disputed position under test. Keeping all bases fixed, the resulting signed link is impossible. This forces two odd walks (§2) and continues minority steps through private pins (§3), with no restriction to the exchange. If deletion of a single private position makes the link bipartite, there must be two odd cycles through that position with different sign requirements (§4). Section 6 frees both endpoint stars together and forces alternating conflicts between actual tips. A single odd cycle, even one paid for by the tight-exchange contacts, is insufficient.

This gives conditional exclusions of reuse. It does not prove that all possible links in a first failure fail the test.

## 1. Glue only the agreements and one selected position

Use [README §§1–2](README.md) and [PrivateEnds §§1–2](PrivateEnds.md). Work with the two actual signable remainders on $D$ plus their respective six labels. Minimize the number of disagreements on $D$ over the two full signings. A closest completed pair from PrivateEnds qualifies. We need no secondary minimum. Statements about live selections require those selections on this same pair.

Fix $o\in D$. In copy $i$ take as positions all neighbours $b$ of $o$ in its actual remainder for which $ob$ is marked there. For every triangle $obc$ impose on positions $b,c$ the sign of the **base** $bc$ in copy $i$. A constraint of sign $s$ forbids giving both positions sign $s$. Include the entire link, in particular the roots, all private positions and every exterior position outside any live selection. No artificial comparison edges are needed.

Identify the two occurrences of $b\in D$ precisely when the spokes agree. The marked positions in $D$ are the same in both copies by rank-$q$ rigidity. Retain both constraints if a base has opposite signs in the two copies. Call this satisfiable system $L_0$, with its original assignment. For a disputed $op$ let $L_p$ additionally identify $p_1,p_2$. All other disputed positions stay separate.

**One-dispute test.** $L_p$ is unsatisfiable. A solution would simultaneously recolour all marked spokes at $o$ in both actual graphs, preserving every old agreement and gaining $op$. All triangles through $o$ are tested, no other triangle changes, and bare edges are untouched. This contradicts minimal distance. More generally on $L_0$ one may split any $k$ agreement positions and identify any $k+1$ disputes and still obtain an impossible system. This allows movement of agreements far from the original pin.

Both systems have triangle-free underlying simple graphs. Each constraint projects to an edge of $G[N_G(o)]$ and an underlying triangle would project to a triangle there, impossible. The projection need not be injective on a longer walk. Signs of parallel constraints are retained.

The following tests allow opposite signs on a pair.

## 2. Two walks for each disputed position

Write $b^s$ for a literal requesting sign $s$. On a constraint of sign $s$ add both implications
$$
 b^s\longrightarrow c^{-s},\qquad c^s\longrightarrow b^{-s}.
$$
For the moment work on $L_0$. As in Reuse §3, requests are infeasible exactly when some request reaches the complement of one of the requests, including itself. This follows by closing the requests under implications and using contraposition. If there is no clash, override a satisfying assignment on the closed requests. Every constraint touched by a new offending value would force its other end safe.

Write $t_i$ for the original true literal at $p_i$, and $\bar t_i$ for its complement. Exactly one of the following holds.

* **Forced values.** There are paths $\bar t_i\leadsto t_i$ for both copies.
* **Exchange of values.** There are paths $t_1\leadsto t_2$ and $t_2\leadsto t_1$. There is also a solution reversing both values.

Indeed all solutions have opposite values at the two positions by §1. If there is no reversed solution, both original values are forced. Otherwise requesting $t_1,\bar t_2$ fails although each request is separately possible. The implication test and contraposition give the first cross path, and interchanging the copies gives the other. Conversely the two paths force the literals to have equal truth values, so in using the dichotomy test for forced values first.

Every displayed path has odd length since signs change at every step. It projects to a closed odd walk based at $p$ in the host link at $o$, of length at least five. In the exchange case each path must traverse an identified agreement position, since no other position allows passage between copies. A shortest path there visits only true literals, hence no position twice in $L_0$. In the forced case each path contains **exactly one** implication from an originally false literal to a true one. There is no true-to-false implication. On that one constraint the old two spoke signs are equal and opposite the base, so the base is minority. Taking the contrapositive of the initial segment in reverse gives two paths of true literals from $t_i$ to the ends of this minority base. Either path may have length zero. The walks need not be disjoint or simple in the host.

## 3. How the walks continue beyond a pin

On a true-to-true step $b\to c$ in copy $i$, the base $bc$ has the old sign of $ob$ and the opposite sign to $oc$. Thus $oc$ is minority. The following orientation is useful. Trace a true path **backwards** starting at its target. While both positions are disputed in $D$, the step from $c$ back to $b$ follows the first-copy disagreement arc if $i=1$ and follows the reverse of that arc if $i=2$. Indeed $oc$ is the minority in copy $i$ and $ob$ has the other sign. This includes fully disputed triangles. At the first agreeing position $b$, if $c$ is disputed, $bc$ must itself be disputed, since otherwise changing only the minority makes the other copy constant. There is then the same directed step from $oc$ to $bc$ in the copy-$i$ orientation. If $b$ is a wing label, it pins $oc$ in copy $i$.

Thus in the exchange case the two cross paths supply both directions from the two copies. At the first wing pin the implication path still has to continue backwards, since its initial position belongs to the opposite copy. At a private position it must use an incident base of the opposite sign on the next step. It cannot simply go back on the same constraint. Switching copies is possible only at an agreeing exterior spoke. Even a route passing through several private labels must obey this test. These are linked implications, not a claim that an arc of the comparison graph is defined on a private edge.

For the forced case read the two true paths **forwards** from $t_i$. This direction uses minority at the next position, so it need not follow the previous disagreement orientation. At a private position the path must either continue or meet the one minority base joining the two paths. The joined odd walk alternates constraint signs at every internal position. Thus even when one of the old dispute walks ends immediately at another private pin, that pin alone cannot supply the required certificate. The two-walk test is an independent necessary condition at that edge, not a prescribed continuation of every previously chosen walk.
### Every actual pin has an incoming even cycle

There is a continuation even for a pin **not** on either selected implication path. In either single actual copy, take the directed graph on true literals alone. Every position $b$ has an incoming step. Indeed $ob$ is marked, and by rank-$q$ edge criticality it is minority somewhere in that very signing ([README §2](README.md)). The other spoke in such a triangle gives exactly the required predecessor. Thus following predecessors from any position until a first repetition gives a directed simple cycle and a path from it to the position. The cycle is even by sign reversal and has length at least four, since a single actual base cannot give both directions between true literals. This cycle is in one actual link. The odd walks above use the two copies and have a different role.

For instance suppose $ta,tb$ are both pinned positively by $v$ on the second side. At centre $t$ the true graph has both arrows $v\to a,v\to b$ since $tv,va,vb$ are negative and $ta,tb$ positive. **Every** incoming arrow $d\to v$ supplies both continuations and requires $td,vd$ positive. Such $d$ misses both $a,b$ by clique freedom. Thus the two pins use a common incoming chain from an even cycle. The chain can meet an arm again, and the cycle need not contain $v$. If a selection in $D$ contains $t$ and avoids the positive neighbours of $v$, the predecessor $d$ is necessarily outside that selection.

This continuation can be applied again at the opposite end of the spoke. At centre $a$ the pin on $ta$ requires a predecessor $f$ with $af,vf$ positive. The two predecessor sets for $t,a$ are disjoint, again by clique freedom. At **any** positive pin $ab$ of Tight on a retained base the two sets are precisely the positive witness lists there. Hence the outside-witness and fixed-part tests there apply to every first predecessor, even if the original dispute walk ended at the pin.

## 4. Odd cycles with prescribed signs at private positions

Apply this section to $L_p$ with all its parallel constraints. An impossible component must contain the glued position and use both copies, since splitting $p$ restores satisfiability. It must have a non-bipartite underlying graph, since a bipartition splits every constraint. It cannot be made bipartite by deleting one **constraint**. Otherwise colour the rest properly and reverse colours to satisfy that constraint.

Suppose deleting one private position $v$ makes the underlying graph bipartite. For **each** sign $s$, some component of the deletion has contacts to $v$ by constraints of sign $s$ on opposite shores. Otherwise assign $v$ sign $s$, orient each component so its $s$-contacts have sign $-s$, and obtain a solution. Join the opposite contacts by a shortest path in their component. This gives an odd cycle through $v$ with both incident constraints of sign $s$, of length at least five. A private position belongs to one copy only and each of its incident pairs has a single sign. Thus the two cycles use **four distinct incident edges**. They are simple cycles in the split-position graph and may project to walks. This is stronger than just needing a cycle through the position.

There is a simultaneous version for detours through other pins. Delete any set $K$ of positions leaving bipartite components. Give the deleted positions variables for their signs and each remaining component one variable for its orientation. Keep constraints within $K$. For each incidence $bd$ with $b\in K$ and $d$ on a shore of a component, forbid the conjunction that $b$ takes the base sign and the orientation gives $d$ that same sign. The resulting binary clauses must be impossible. A solution would colour the whole link. Equivalently for each internally admissible sign assignment on $K$, some component must receive demands for both orientations. This is a sufficient construction of a colouring, so failure to colour in this restricted way alone does not prove impossibility of the original system.

One may for example take all private positions and both root pairs, plus positions meeting the remaining odd cycles on the exterior. The two shores then propagate demands **through all exterior labels**, irrespective of membership in the exchange. For an exact test with no bipartite assumption, use the implication criterion of §2 on $L_0$ for both ways of equating $p_1,p_2$. In particular no guess of signs on private spokes is necessary.

## 5. Application to the tight return and to remote disputes

Use [Tight §§1–4](Tight.md) with private label $v$, incoming witness $w\in D$, and $za$ first-positive. The second signing has $zw,aw$ positive and $za$ negative. For each second-only $e$ among $wa,wz$, the old segment $e\to za\to ab$ remains. Apply §§1–4 at both ends of **each** disputed edge of this segment, and also to every disputed edge in $D$ on any longer entrance, including a base on a two-step detour. A single successful recolouring at any of these positions contradicts closest distance. The walk test uses full links even for an edge with both ends outside the exchanged tops.

In the shared positive case $vw$ is positive and $va$ negative. Suppose $wa$ is second-only and take $o=w,p=a$. The incident constraint $av$ is negative. On the second copy the spokes at $a,v$ are both positive. Thus the constraint can occur in the forced path for the second copy only at the unique false-to-true step, and cannot occur on either true cross path. In fact a shortest second forced path using this constraint must use it first or last, since a shortest path cannot revisit its initial or final literal. The adjoining constraint at $v$ must be positive. In particular in the exchange-of-values case the two odd walks must avoid that constraint altogether.

There is a separate obstruction on $L_a$ when deletion of $v$ leaves a bipartite graph. The return cycle of Tight §4 starts at $v$ on a positive constraint $vd$ and ends on the negative $av$. Even if it lifts to this split link it supplies neither of the two required same-sign cycles at $v$. In particular if the only negative contact of $v$ in this link is $a$, or if either sign of contacts lies on just one shore per component, shared reuse fails. With more private pins apply the simultaneous orientation test. If a projected walk does not lift because it would have to switch copies at another disputed position, it cannot be counted as a path in §2.

The same one-position test applies directly to either disputed arm pair under closest signings, without tightness, positive sharing or even the initial live projection. For example reuse is excluded if at either endpoint of a pinned pair the split link becomes bipartite on removing the pinning position and that position has at most three contacts. Here the counted contacts are in the full link, including the other private positions.

### Counting the other contacts simultaneously

Let $E$ be any graph of disputed bases in $D$ pinned positively by the same second private $v$, including arm and off-tip bases when available. At each endpoint $o$ choose an incident $op$ for which $L_p-v$ at centre $o$ is bipartite. Restrict to endpoints where this is possible. Define $C_s(o)$ to consist of neighbours of $o$ adjacent to $v$ by a base of sign $s$ in the second remainder. These are exactly the sign-$s$ contacts at position $v$ in that split link, because $ov$ is marked and the constraint uses only copy two. Section 4 gives at least two actual labels in each list. For adjacent endpoints the lists are disjoint even across signs, since a common label would complete a four-clique.

For every nonempty subset $I$ of the tested endpoints and each sign separately this implies
$$
 \left|\bigcup_{o\in I} C_s(o)\right|
 \ \ge\ \left\lceil 2|I|/\alpha(E[I])\right\rceil .
$$
Indeed each label can occur on an independent set only. For even one tested pair this requires four distinct positive and four distinct negative neighbours of $v$. For a shared tip $t$ pinned to both $a,b$, neither $a$ nor $b$ can pay for any positive contact, and the two positive contacts at $t$ must be separate from all positive contacts counted at either old endpoint. When $v$ misses both extra roots, at most four of its neighbours in its wing are available (one paid root and three private labels). Thus already for one tested pair at least four of the eight required neighbours lie in $D$. These counts concern signs at $v$. Only the predecessors above also require the prescribed sign at $o$.

## 6. Coupling both endpoints through all their tips

One can do more than test the two centres separately. Fix the disputed edge $op$ to the **same** sign $s$ in both copies. Free every other marked edge at $o$ or $p$ in both actual remainders. Preserve old agreements among these free edges, identifying their positions as in §1, with no other identifications. The joint system must be impossible for **each** $s$ by the same distance argument. There is an exact reduction to two families of odd paths.

Delete the tested positions $p_1,p_2$ in the system at $o$ and $o_1,o_2$ in the system at $p$. Call these the two residual systems. They have disjoint variables and are separately satisfiable by the old signs. They encode precisely the triangles containing just one centre. The remaining triangles to test have both centres. Index them by terminals $(i,b)$ for each common tip $b$ of $op$ in copy $i$. At each terminal at least one of $ob,pb$ must take sign $-s$. Choose one of the two centres to supply this sign, even if both can.

At centre $o$ draw a conflict between two terminals (allowing equality) if in its residual system the request for $-s$ at the first reaches sign $s$ at the second. Use the corresponding spoke positions, including any identifications. This relation is symmetric by contraposition. Repeat for $p$. A loop forbids choosing its centre for that terminal. Each conflict is an odd alternating path starting and ending on constraints of sign $-s$. Its length is at least three because distinct host tips of $op$ are nonadjacent, and at least five if the projected tips coincide.

**Joint test.** There is no assignment of terminals to centres with each centre's class independent in its own conflict graph. Otherwise each class of requests is simultaneously feasible by the implication criterion. Combining the two solutions splits all remaining triangles and improves the distance. Conversely any successful recolouring of these stars gives such a partition. Unlike separate tests, this allows the responsibility for a triangle to move from one end to the other. It still uses the original signs on every edge missing both centres.

Here is a consequence for the reused pin. Take $op$ second-only and $s$ negative. The old signs already cover every terminal except precisely those second-copy tips pinning $op$ positively. If the only such tip is $v$, deleting its terminal leaves a feasible partition. Encode assignment to each centre by one of two complementary literals. A conflict at one centre implies that choosing it at one end requires the other centre at the other end. For **each** choice of centre at $v$ there must be an odd closed walk of alternating centre conflicts from $v$ back to $v$ starting and ending at that centre. Indeed propagate that choice. If the closure has no clash, override the feasible partition off $v$ on all reached terminals and assign $v$ as requested. A violated conflict touching a changed choice would have propagated the opposite choice at its other end. Hence the closure clashes, which by contraposition gives a path to the opposite choice at $v$. A loop is allowed, but then it costs a full odd return of length at least five in the corresponding residual link.

For several positive pins the same proof applies to any inclusion-minimal subset whose reinsertion destroys feasibility, at every terminal of that subset, using only those pins and the previously covered terminals. Thus a different private pin can replace the reused one in this argument only by participating in an actual obstruction. We do not infer that every available pin belongs to a minimal subset.

For a sole positive pin the first constraints on the two walks out of $v$ must be positive bases $vd$ at the $o$ end and $vf$ at the $p$ end. The labels $d,f$ are distinct by clique freedom and neither is a tip of $op$. If a conflict path switches copies it must do so on a retained agreement. Its internal labels may be outside all exchanged selections. This test therefore couples remote paths in the two links without declaring that the two entire signings agree on $D$.

## 7. Remaining obstruction

These are paper implications. There is no proof that a required link must admit a recolouring. The two odd walks may run through agreeing positions far outside the exchange or through other private labels. Several independent odd cycles can survive deleting the reused label. Even the two-centre partition can be obstructed by alternating conflicts involving remote labels. The unrestricted first-failure exclusion remains open.

## 8. Deterministic local controls

Run [through.py](through.py) with assertions enabled from the repository root.

~~~text
python -B RamseyRelative/Parallel/120-domains/through.py
pentagons agree, forced, exchange 1022 2 0
paths agree, forced, exchange 1020 0 4
three terminals, impossible insertions 961
~~~

The script tests all $2^{10}$ sign assignments on each of two link shapes. In the first, two disjoint pentagons each contain one copy of the tested position. In the second, two length-two paths from the first copy and two length-three paths from the second meet at a common agreement position, with distinct internal vertices. It checks triangle freedom after identification, enumerates all spoke assignments before identification, and compares feasibility of both equal values with implication reachability. The last two columns separate the impossible identifications by whether the two values can be exchanged. Both behaviours really occur in signed links. The terminal check enumerates all $2^{12}$ pairs of conflict graphs with loops on three terminals. When deleting terminal zero gives a feasible partition, it checks that reinsertion fails exactly when the two returns exist. These controls do not provide full first-failure graphs. No Lean compilation or fixed-order search is claimed.
