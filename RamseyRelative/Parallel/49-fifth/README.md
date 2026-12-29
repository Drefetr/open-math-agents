# 49 · One bare contact, three cover vertices and a fifth site

**Partial comparison, on paper.** The full one-bare cost-four implication remains open. The following results hold for each specified realization separately.

* §§1–2 give the exact simultaneous test and a sufficient rank bound combining matching choices with flips on both supports. In a minimal failure the rank deficit increases strictly from every proper subfamily. Each matched contact in a critical demand has a distinct opposing demand at the **same** flips.
* §3 gives a different repair at cap $C-1$. For each common neighbour of the two specified pools one can clear all its legs to one pool. There is an exact two-literal test for this construction. **If both choices are locally available everywhere and the graph of conflicts is bipartite, the full comparison holds**, even when the crossings do not form a matching. With one crossing and at most one blocker per required pair the test reduces to local prohibitions and conflicts among forced choices.
* §4 gives a five-site path construction after erasures. For example **one crossing whose erasure preserves $\alpha\le C-1$ in $T$ is paid if either endpoint lies on either support**, with no condition on the components. The proof also covers simultaneous erasures. A remaining single crossing gives three disjoint independent top transversals two vertices below the smaller extremal order.
* [Witness](Witness.md) realizes an inclusion-minimal obstruction with one crossing **on both sides of every signing off the same root**. Even the whole pre-marker graph plus all host neighbours of the deleted labels is too small a domain for the fifth row. Six nonextendible near sets suffice. A three-point unrestricted row works. This separates the domain restriction from the desired theorem below extremal order.

## 1. Setup and the exact joint test

Take a finite $K_4$-free host $G$ with safe cap $C\ge8$. A safe set avoids triangles and edges in no triangle. All safety tests use marks of $G$. On $F=G-r$ take a triangle-free host subgraph $K$ containing the ambient bare edges and hitting each surviving triangle. Call retained marked edges red and omitted ones blue. Write $N=|F|$, $q=C-1$ and $M(j)=M_3(j)$. The target is a triangle-free graph of order $N+1$ and independence at most $C$.

Use [40 §§1–4,9](https://github.com/Drefetr/open-math-agents/blob/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78/RamseyRelative/Parallel/40-one/README.md). The bare neighbour set of $r$ is $\{b\}$, $L$ is the link on its marked neighbours, and $A=\{x,y,z\}$ covers all blue edges of $L$. After the easy cases take $xy$ red, $xz,yz$ absent in $G$. In particular $b$ misses the entire link. Put $T=K-\{b,x,y,z\}$. For each removed $i$ let $R_i$ be its retained row into $T$, and for $i=x,y,z$ let $P_i$ be its blue link contacts there. **First add every addable $zP_z$ edge** to $K$ and update the rows. The new contacts are mutually independent by triangle-freeness of $L$, so these additions work together. Each remaining $p\in P_z$ sees some member of $R_z$ in $T$.

Every independent set of $T$ is ambient-safe and can take $r$ since no omitted link edge survives there. Thus $\alpha(T)\le q$. Each $U_i=R_i\cup P_i$ for $i=x,y$ hits every independent $q$-set of $T$ since a miss can take $r,i$ safely. The two displayed parts are independent and disjoint, and $U_x,U_y$ are disjoint by the red edge $xy$ and $K_4$-freeness. In detail a shared retained contact gives a retained triangle, while a common contact involving a $P$ lies on the link and gives a clique with $r,x,y$.

Write $B=R_b$, $D=R_z$ and $S=B\cup D$ in this report. For a **top** (independent $q$-set) each of
$$
                  S,\quad B\cup R_i,\quad D\cup R_i\quad(i=x,y)
$$
is a transversal. For a **near** (independent $(q-1)$-set) each $S\cup R_i$ is a transversal. Append the two or three corresponding nonadjacent labels in $K$. In particular a near avoiding $S$ hits **both** retained rows.

In a failure $N=M(C)$ by the side bound. Since $N-4=|T|\le M(q)$ and [Gap](../48-synthesis/Gap.md) gives $M(C)\ge M(q)+4$, equality holds throughout. A useful positive rule even before assuming failure is that a triangle-free graph on $|T|+1=N-3$ points at cap $q$ pays the target by that same gap. We never require a stronger consecutive difference, an inherited local pattern, or minimum marked size.

### Arbitrary exterior

For this equivalence only, take **any** triangle-free $T$ of cap $q$ and any two disjoint bipartite supports meeting every top. Colour each induced support properly with two colours. Put its two shores on opposite sites of a four-cycle, as their rows into $T$. Add an isolated fifth site relative to the cycle with independent row $Z\subseteq V(T)$. The graph is triangle-free. It has cap $C$ exactly when

1. $Z$ hits every near missing all of $U_x$ or all of $U_y$.
2. For every top missing $Z$, its trace on **each** support sees both colours.

Indeed without the fifth site, using two sites means an opposite pair and costs a top. With it, one cycle site would overflow with a top missing its shore, and an opposite pair with a near missing its support. These are all possibilities. After condition 1, every surviving top meets each support in at least two vertices. Otherwise delete its only contact to contradict 1. The converse shortcut of deriving all nears by such deletions fails in [Witness §3](Witness.md#3-six-near-demands-and-the-escape).

Fix reference bipartitions with bits $c_i(v)$ and one variable $f_{i,J}$ per component $J$ including isolates. The colour is $c_i(v)\oplus f_{i,J}$. A trace seeing both reference colours in one component is automatic. Otherwise keep the one signed bit per touched component. Require these bits not all equal, equivalently require at least one pair to differ. One bit gives **no** such option. All traces use the same variables. For fixed $Z$ the two systems of flips separate, but both must work for that $Z$.

### What survives changing shores

The whole pool $S$ hits every demand for **every** colouring by the row facts above. Any demand missing $D$ also meets $P_z$. Otherwise a top can take $z,r$, and a near missing $U_i$ can take $z,i,r$. The old vertices with $z$ (and $i$) are independent in $K$, and all root triangles are excluded, using $iz$ absent.

Consequently for
$$
 Z_0=D\cup(B\setminus N_T(D)),\qquad E=B\cap N_T(D)
$$
every miss, at any flips, contains **together** a point $a\in E$ and $p\in P_z$. Each sees $D$, and they are distinct since $b$ sees no link point. This survives further independent enlargement of $Z_0$. Also each missed top meets both $R_x,R_y$ even if the changed colours make its traces monochromatic. A different orientation or completion must supply its own graphs and demands.

A useful unrestricted trial is $Z_1=P_z\cup(D\setminus N_T(P_z))$. It is independent. A missed demand contains two points of a host triangle through $z$ **outside the root link**, with their mutual edge blue and at least one a retained neighbour of some $p\in P_z$ as well as of $z$. Indeed all surviving $D$ contacts see $P_z$, so are marked at $z$ and off the link by triangle-freeness of $L$. No link neighbour of $z$ is available. Attempt the same additions as above. Only a triangle at $z$ with two old points can fail, and it has a retained leg. If $|P_z|=1$, both legs cannot be retained since their endpoints would see the same $p$ and form a $K_4$ with $p,z$. The triangle then has just one retained edge.

## 2. A mixed rank bound and exchanges

This section applies to arbitrary exteriors as in §1 with an induced matching plus isolates on a pool hitting all tops and all required nears. For a row restricted to this pool take every isolate and one endpoint of each edge. Any independent choice extends to such a row without losing feasibility. Discard demands containing isolates. Keep one clause per remaining required near and one per remaining top **per support**, discarding automatic clauses. A clause is paid by any of the following options.

* Select a matched endpoint in the set.
* For a top, make two of its signed component bits on this support differ.

Since the sets are independent each matching edge supplies at most one endpoint per clause. Form a multigraph of options on one bit per matching edge, all flip bits and a fixed zero vertex. Each option is a prescribed parity on an edge. Endpoint options join their bit to zero and component options join the two bits, with parity $1\oplus c_i(v)\oplus c_i(w)$. For a family $\mathcal A$ let $\rho(\mathcal A)$ be the size of a spanning forest of **all** its option edges, ignoring parity. Equivalently count the distinct matching variables plus vertices minus components in each support's option graph.

**Rank test.** A row and common flips exist if $\rho(\mathcal A)\ge|\mathcal A|$ for every subfamily. In any inclusion-minimal infeasible family $\mathcal F$,
$$
 \rho(\mathcal F)-|\mathcal F|
    <\rho(\mathcal A)-|\mathcal A|\qquad(\mathcal A\subsetneq\mathcal F).
$$
In particular the full rank is at most $|\mathcal F|-1$. Deleting $k>0$ clauses removes at most $k-1$ units of rank.

For the sufficient test select one edge per clause forming a forest. Here is the proof by induction on clause count, allowing loops of rank zero after contraction. The empty and single cases are immediate. If a nonempty proper subfamily is tight, solve it first and contract its forest. For any remaining family the new rank is the rank of its union with the tight family less the tight rank, so the bound persists. Otherwise fix any nonloop in one clause, contract it and use the unit slack on every nonempty remaining family. In either case lifting gives the forest. Its prescribed parities are consistent by propagation from a root in each tree.

For strictness, suppose a proper subfamily minimizes rank minus size. Satisfy it by minimality and contract each connected component of **all its options**, keeping relative bit values fixed. Whole components may still complement, except the one containing zero. Each remaining subfamily now has rank at least its size by the minimum property. The forest argument with parities adjusted by the fixed offsets extends the solution, impossible. This proves strictness even for empty-option clauses.

**Exchange on actual traces.** Fix a clause of a minimal obstruction and satisfy all the others. This assignment fails the chosen clause. For each of its matched endpoints toggle that matching edge alone. The chosen clause now passes, so a different clause fails, containing the opposite endpoint. The two old sets have no other opposing matching pair since every other endpoint of both was avoided simultaneously. The partners for distinct toggles are distinct, all with the same flips. For a top with at least two signed components, toggling any one touched component similarly exposes another top on the same support. Its trace had that component alone on one of its two colours before the toggle. These conclusions require neither independent recolouring per trace nor extension of a near to a top.

There is a related exchange for unrestricted rows. In a minimal infeasible family take a row and flips failing only one clause. For each point $s$ of that set replace the row's neighbours of $s$ by $s$. A newly failed clause avoids $s$, had a nonempty intersection with the old row entirely inside $N_T(s)$ and has no passing colour option at those flips. This follows directly by independence of the replacement. The matching rank bound itself concerns the restricted domain.

## 3. A repair by changing the exterior at cap $q$

Here is a second use of the simultaneous $a,p$ witness. It does not need the matching assumption. The graph constructed in this section need only be triangle-free on the exterior.

### The two pools

Take $Z_0$ as in §1 and let $I=E$, $J=P_z$. They are disjoint independent sets in $T$, both off $Z_0$. Insert **all** missing $I$–$J$ pairs, even nonedges of the host. Allow erasures in $T$, keeping the following conditions.

* Retain all ambient bare edges in $T$ and all root link edges there. Keep $Z_0$ independent.
* Hit each host triangle on $V(T)\cup\{b,z\}$ using the edited exterior and the unchanged contacts of $b,z$. Require triangle-freeness on the edited exterior $T'$ alone.

Then $\alpha(T')\le q$ by adjoining $r$ safely. A $q$-top missing $Z_0$ must meet $I$, or it misses $B,D$ and takes $b,z$ safely. It must also meet $J$, or it takes $r,z$ safely. The triangle hits justify safety even after erasures, and surviving root triangles with $z$ need a contact in $D\cup P_z$. The complete join forbids meeting both pools. Thus one more vertex on $Z_0$ gives cap $q$, paying the full order by §1. There is no claim that $T'$ extends to a signed side.

### Exact choices for the join and erasures

For each point $s$ with **both** $I_s=N_T(s)\cap I$ and $J_s=N_T(s)\cap J$ nonempty, take one Boolean choice. Erase all $sI_s$ or all $sJ_s$. Such centres are outside the pools. These erasures prevent every new triangle. A new triangle must use a single new pair since the pools are independent. Conversely every pair of $I_s\times J_s$ was absent by triangle-freeness. Its new triangle at $s$ requires erasing one incident leg. Thus at least one whole side at $s$ must go. Given any successful erasures keeping the join, keep just one such whole deletion per centre and restore the rest. No new triangle can result by the same check, hits can only improve and $Z_0$ stays independent. This proves exactness for this edit model.

Forbid a choice deleting a protected bare or link edge. In each host triangle required above that has no guaranteed hit after the additions and fixed contacts, forbid deleting all its original hits. There are one or two hits in the original $K$. Thus these are local prohibitions or clauses on two centres. This includes two hits removed at a single centre. When a triangle is already paid by the join it imposes no prohibition.

A two-centre prohibition always forbids **the same choice** at both ends. The erased legs have a common pool endpoint and their other ends $s,s'$ are distinct centres. Their edge $ss'$ is blue. Consequently the simple graph of conflicts is triangle-free, since three blue edges of a host triangle are impossible in the original signing. There may be both prohibitions on one edge. If neither choice is locally forbidden anywhere and this graph is bipartite, choose opposite options across every edge. More generally the exact test is ordinary two-literal satisfiability. For a forbidden combination of two choices, either choice forces the opposite of the other. Local bans force the other choice. Infeasibility is equivalent to mutual reachability of opposite literals for some centre. Necessity of consistency follows by propagation, and otherwise choosing the later literal in a topological order of the strongly connected components works by contraposition.

**Single active $b$-contact.** Suppose $I=\{a\}$, as for one crossing. If each $ap$ has at most one common neighbour in $T$, there is no prohibition on two centres both erasing toward $J$. The same holds if every blocked $ap$ is a host edge. Indeed two such centres $s,s'$ would both see $a,p$, and the host edge $ss'$ would make a $K_4$. In either case the join works exactly when no centre is locally forbidden both ways and the centres forced to erase toward $I$ have no mutual prohibition of that choice. Choose the $J$ side everywhere else. This proves a comparison subcase with no requirement on either support's components.

More generally if no local choices are forbidden, a failed join forces an odd cycle of at least five centres. In the singleton case with both options allowed it also forces a $p$ with $ap$ a host nonedge and two adjacent host common neighbours retained to both $a,p$. Otherwise all centres could erase toward $J$.

### Other simultaneous insertions

For example take the same $Z_0$ and instead $I=R_x\setminus Z_0$, $J=R_y\setminus Z_0$. Keep the triangle hits on all of $F$ with the four deleted rows fixed. The two pools are independent and disjoint, and any missed top must see both by adjoining $x,z$ or $y,z$ safely on a miss. The entire proof works again. In this version every centre with contacts $a\in I,p\in J$ exhibits a retained pentagon $x,a,s,p,y,x$. Start each test with the original side.

## 4. A path instead of the cycle after erasures

Write $X=R_x$, $Y=R_y$, $P=P_x$. Erase all crossings inside $S$ from $T$ to form $T^-$. Thus $S$ becomes independent. It suffices that

1. $\alpha(T^-)\le q+1$,
2. every independent $(q+1)$-set of $T^-$ meets each of $X,Y,P$,
3. every independent $q$-set of $T^-$ containing an erased pair meets $U_x$.

Interchanging $x,y$ gives another test. In particular, **if $\alpha(T^-)\le q$ and $U_x$ covers the erased pairs then the comparison holds**. This allows any number of crossings. For a single noncritical crossing either support containing either endpoint suffices. Here noncritical means that erasing the edge preserves the bound $q$.

Use the four-site path with consecutive rows $X,Y,P,B$ and the isolated fifth site on $S$. The rows are independent and consecutive ones disjoint, including $P,B$ since $b$ sees no link point. The available independent pairs of path sites have rows $X,P$ or $X,B$ or $Y,B$. Their unions hit all old tops by §1 and hit every new $q$-set by condition 3 and the presence of a $B$ endpoint. Every $(q+1)$-set is new, so sees $B$ as well as the three rows in condition 2. This pays all sets without the fifth site. With it, the old part avoids $S$, hence exploits no erasure. It cannot be a top, and a near must meet both $X,Y$ by §1, ruling out all path pairs. Smaller sets fit since the path has independence two.

For a single crossing $av$, $a\in B,v\in D$, condition 1 is automatic. Any offending $(q+1)$-set gives two original tops differing only by $a$ versus $v$, missing the same indicated row. A failure of condition 3 gives two original nears differing only by that exchange and missing $U_x$. The converses follow by union.

If this one crossing is noncritical but comparison fails, **both** supports have such pairs of nears, and $a,v$ are outside both supports. Both endpoints must see each $R_i$ in $T$, and $v$ must see each $P_i$. Indeed if an endpoint misses $R_i$, add it to that row in the path starting with $R_i$. Its only adjacent row is the other retained row, which excludes the endpoint. If $v$ misses $P_i$, add it to $P_i$ instead, using $v\notin B$. Either enlargement pays all new $q$-sets.

There is a stronger restriction for each $i$. Replace $P_i$ in its path by
$$
              (P_i\setminus N_T(v))\cup\{v\}.
$$
This row is legal, and the only new obligation is on old tops missing $R_i$. Thus failure supplies an old top avoiding $R_i$ with **all** its nonempty $P_i$ trace in $N_T(v)$. It misses $v$ and has at least two neighbours of $v$ in total. Otherwise swapping its sole such neighbour for $v$ misses $U_i$. No claim of the identical $P_i$ augmentation at $a$ is needed, since $a$ lies in the last row.

### Three disjoint transversals at the smaller order

Still with a single crossing, now allowing a critical edge, put
$$
 J=T-\{a,v\},\qquad
 L_1=N_T(a)-\{v\},\qquad L_2=N_T(v)-\{a\},\qquad L_3=S-\{a,v\}.
$$
These are pairwise disjoint independent top transversals of $J$. Independence and disjointness use triangle-freeness and the **unique** edge on $S$. For the first two append the removed vertex on a miss, and for the third use §1.

Choose any one as centre row and the others as leaf rows. Enlarge either or both leaf rows independently, preserving their independence and avoidance of the centre row. If their union hits all $(q-1)$-sets of $J$, add the three sites on a path with this centre. Every singleton costs a top and the leaves together cost a near. Thus $|T|+1$ at cap $q$ pays the comparison. In failure $|J|=M(q)-2$, each two rows already give an extremizer using adjacent sites, and **every** pair of leaf enlargements misses a near.

For example take leaves $L_1,L_3$. Any missed near $I$ extends by $a$ to a top of $T$ missing $D$, so meets $P_z$ and both $R_i$ (for the latter the contact could be $a$). For $P_z$ one can simultaneously put all its members off $L_2$ missing $L_1$ in the first leaf and those off $L_2$ missing $L_3$ in the second. They are independent and overlaps are allowed. Hence there must be such a near whose nonempty $P_z$ trace lies entirely in
$$
             L_2\ \cup\ (N_J(L_1)\cap N_J(L_3)).
$$
Here $P_z$ misses both endpoints $a,v$. This restriction combines smaller-order extremality and actual host contacts.

## 5. Scope and hand-off

The first unresolved implication is already a **single** crossing at full order. Can one exclude simultaneous failure of the join choices in §3, the five-site tests and the three choices of centre in §4? In the noncritical case the two pairs of exchanged nears and the two concentrated top traces of §4 must coexist in one exterior. In the critical case one should also retain the two exchanged tops whenever condition 2 fails. The [witness](Witness.md) shows why a proof using only the restricted pool, even enlarged to all host contacts of the deleted labels, needs further hypotheses. It does not decide arbitrary $Z$ at extremal order.

For synthesis, use §2 as a sufficient certificate and as a necessary condition on minimal obstructions. Apply §3 directly to blocked joins, including before analysing component flips. The §4 path and the three-site comparison do not require a passing fixed-cycle row. None of these arguments uses a signing of a reconstructed graph, minimality after changing the host, or a claim that intrinsic safety follows from ambient safety. If testing another signing, recompute every row, pool, exterior and trace. No conclusion here addresses all higher costs.

## 6. Provenance and verification

The refreshed source research/rr-48-synthesis was
**ef91ca1297a9101534ebece183f110f9645d2282**, identical to the reference. There were no intervening changes. Git transport failed certificate validation. The GitHub connector supplied the isolated research/rr-49-fifth branch at that SHA (previously absent), the sparse reading copy of [48](../48-synthesis/README.md), [Bridge](../48-synthesis/Bridge.md), [Gap](../48-synthesis/Gap.md) and the separate reports [40](https://github.com/Drefetr/open-math-agents/blob/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78/RamseyRelative/Parallel/40-one/README.md) and [38](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/README.md) at the requested pins. The construction also uses [31](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md) and the sender lemma linked there.

All new results are paper arguments, including the parametric construction. There is no finite census, negative computational inference, solver step or new kernel-checked result. The four-point inequality is used at the proof scope of Gap. No build, resource limit or computational certificate is needed. To verify publication from a clone with Git, expect one parent equal to the base, just two additions in this directory (README.md and Witness.md), and no whitespace errors.

~~~bash
set -eu
git fetch --no-tags origin refs/heads/research/rr-49-fifth
head=$(git rev-parse FETCH_HEAD)
base=ef91ca1297a9101534ebece183f110f9645d2282
test "$(git show -s --format=%P "$head")" = "$base"
git diff --name-status "$base" "$head"
git diff --check "$base" "$head"
git diff "$base" "$head"
~~~
