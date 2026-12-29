# Free and Sides on one exterior

Both main implications pass. Two weaker sufficient hypotheses follow from the proofs below.

* **Free** needs both independent blockages on the sign under study, but an outside bipartite transversal on **just one** of its shores suffices.
* **Sides** allows removal of **both endpoints of one retained matching edge** from the neighbourhood union. For actual contacts this forces a pentagon avoiding a prescribed matched pair in any failure of unrestricted comparison.

These are paper results. The finite controls below use abstract data. Neither theorem needs criticality or saturation.

## Common assumptions and ledger

Use a triangle-free graph $J$ on $P$ with $\alpha(J)\le b=C-1$, $C\ge4$. Use all independent sets of sizes $b,b-1,b-2$ as tops, nears and lowers. The links $a,a',c,c'$ have rows $A,A',D,D'$ respectively, each independent and meeting every top. Each shore union meets every near. The matching $ac',a'c$ joins disjoint rows. In a genuine signed input, Split gives these properties by inserting the old root with zero, one or two links of one shore into a missed trace. An exterior edge of such a trace cannot support a triangle with an added link without a retained spoke into the trace. The root has no exterior contact. Use $N=|P|+6$. No ambient insertion rule is applied to the edited graphs.

| Claim in 24 | Additional premises and dependency | Verdict and maximum scope |
|---|---|---|
| Free §1 | Independent top transversals and distances specified below. Use the completion formula of Seven §1 with all site rows free. | Valid, including distance two between $q,c$. Keeps $J$ induced on the direct graph. |
| Free §2, first reductions | Tops exist. Use a disjoint pair and then a local bipartite hit as in 14 §4. | Valid. A failure has at most two components. Split supports in two components need only one outside bipartite hit. |
| Free §2, aligned supports and restriction | Two independent blockages. Restrict on each sign separately with $b-2\ge1$. | Valid. Under the weakened bipartite hypothesis, failure forces connectedness also on the union of the lowers. |
| Free §3 | 14 §§3–4 and 16 Pivot. Distinguish fixed rows, choice of site edges and the remaining demands. | The correction and separation of tests pass. The earlier families and contact profile counts are external inputs to the discussion, unused in the component proof. |
| Sides §1 | An independent pair $E$ meeting every mixed near. Use the $M$ reduction in 18 §1. | Valid. Removing $E$ gives cap $b$. The pentagon interpretation uses the actual two-contact row. |
| Sides §2 | Private hits use only the preceding data. The stated extension uses $B-\{a\}$ independent. | Valid. Erase one designated overlap incidence at a time. The four-cycle keeps $K$ induced and can lose the original incidences of $E$. |
| Sides §3 | Use either the reduced graph or the class 6 masks of 17 §2. | Valid. The class 6 case keeps $J$ induced and only needs one overlap with no neighbour in $E$. The overlap point may belong to $E$. |
| Sides §4 | Actual contacts for pentagons. For the two-sign corollary use 18 §1 and 17 §3. | Valid for one-step comparison. The cycle can depend on the forbidden links and sign. No extension of an unchanged old side is implied. |

## 1. Masks and the correction in Free

For an independent site set $I$, the possible exterior completion is exactly an independent set of $J$ avoiding its rows. With the stated cap, pairs, triples and four-sets must hit tops, nears and lowers respectively. The direct edges are $xy,yz,xv,zv,yt,uv,vw,wt,tu$. Enumeration by excluding the endpoints of each edge gives the following complete lists beyond singletons.

| Sites | Pairs | Triples | Four-sets |
|---|---|---|---|
| Direct | $xz,xu,xw,xt,yu,yv,yw,zu,zw,zt,uw,vt$ | $xzu,xzw,xzt,xuw,yuw,zuw$ | $xzuw$ |
| Delete $xv$ | add $xv$ | add $xvt$ | unchanged |
| Class 6 | $04,05,06,12,13,15,16,23,24,26,34,35,56$ | $056,123,126,135,156,234$ | none |

Use $N(s)$ for open neighbourhoods in the indicated graph and $N[s]$ for closed ones. In this paragraph $B,B',D$ are any independent top transversals, $D$ disjoint from $B\cup B'$. Take $c\in B\cap B'$, $q\in B'-B$ with $N(q)\cap D=\varnothing$, and a centre $r$ outside all three sets, anticomplete to $B$ and at distance at least three from $q,c$. Here $r,c$ are exterior labels. Write rows in order $x,y,z,u,v,w,t$.
$$
 (\{q,r\}\cup(N(c)-N(q)), B, N(r), B', \varnothing, N(q)\cup\{r\}, D).
$$
Neighbourhoods are independent. Subtraction removes all conflicts with $q$, even when $q,c$ have a common neighbour. Distance handles $r$ in the first and sixth rows. The four edges incident to $v$ are automatic. For $xy,yz$ use $c\in B$, $q,r\notin B$, and $N(r)\cap B=\varnothing$. For $yt,ut,wt$ use the hypotheses on $D$.

All pairs use a transversal except $xz,xw,zw$, covering respectively $N[r],N[q],N[r]$. A missed top could gain the centre. The triples $xzu,zuw,xzt$ cover $N[r]$ and respectively $B',B',D$. The triple $yuw$ covers $N[q]$ and $B$. A missed near would become a missed top on adding the centre. The triples $xzw,xuw$ cover respectively the closed neighbourhoods of $q,r$ and $q,c$. All subtracted contacts occur at $w$. The four-set covers all three closed neighbourhoods. In the last three tests a miss gains all indicated independent centres, exceeding $b$.

For a small shared-neighbour example use edges $02,12$ on $0,\ldots,4$ with $b=4$, $B=\{0\}$, $B'=\{0,1\}$, $D=\{4\}$, $(c,q,r)=(0,1,3)$. Without subtraction the first row contains the edge $12$. More generally mere independence of three centres does not suffice for the old 05 construction. In $K_{5,4}$ two singleton hits and the other three centres in the larger part satisfy its abstract pivot hypotheses. At $b=5$ the four independent sites need at least three rows hitting the larger part and at least two hitting the smaller part. No independent row hits both. This refutes that abstract implication only. Singleton hits in the larger part fail to cover the smaller near jointly.

The masks also delimit Free §3. With $X=A,U=A',Y=D',T=D,V=\varnothing$ on the direct graph and $D\cap D'=\varnothing$, $X'\cup W$ must hit tops, nears missing either anchor, and lowers missing both. The individual near demands on $X',W$ come from $xzt,yuw$. After deleting $xv$ with $X=A,X'=A'$ the demands involving $v$ are on $yv,vt,xvt$ plus $xv$ paid by $A$. The edge $zv$ still forbids $V$ on $A'$. With $T$ empty, $V$ must hit tops and nears missing $A$ for every $Y$. Forcing both $U,W$ to hit every top via $yu,yw$ also uses $Y$ empty. The existence of 16 Pivot's preliminary orders says nothing about a common completion $V$ across their remaining tests.

## 2. Disconnected exteriors under one bipartite hypothesis

Assume neither shore admits an independent outside top transversal and at least one admits a bipartite one. Outside is measured against the original shore union. There is a top, since otherwise the empty set suffices. Tops are precisely products of component maxima. Any hitting set must hit all maxima in some component, called a supported component, or local misses could be combined. Restricting to one supported component preserves the global hit.

Suppose a disjoint pair $B,D$ of independent top transversals can be so restricted leaving a component unused. Choose $f$ there and $s\in B$. Use
$$
 (D\cup\{f\},B,N(f),B\cup N(f),\varnothing,
   \{f\}\cup(N(s)-D),D).
$$
Component separation and the subtraction at $w$ give independent rows disjoint along edges. Pairs without a transversal cover $N[f]$. Every triple covers $N[f]$ and a transversal off $f$. The four-set also covers $N[s]$ and $D$, so a missed lower gains $f,s$ off $D$. Thus a disconnected failure has exactly two components by applying this to a matched pair. Neither component has two disjoint independent transversals of its maxima. Each old row supports exactly one component, opposite its matched partner.

If the rows on one shore support different components, so do the rows on the other. Take **the shore with the available bipartite hit**. Localize this hit to a component $K_1$ it supports, partitioning it into independent parts $Q_1,Q_2$. Put $Q=Q_1\cup Q_2$. Let $B$ be that shore's local supported row, disjoint from $Q$, and $D$ its retained partner restricted to $K_2$. Use
$$
 (D\cup Q_1,B,D\cup Q_2,N(s),\varnothing,\{s\},D).
$$
Take $s\in K_1-B$ outside $Q$ if possible. Otherwise take it adjacent to $B$ by connectivity, since $B,Q$ are nonempty. The triangle tests follow from separation and $Q\cap B=\varnothing$. Pairs use $B,D$ or $N[s]$. Triples using $xz$ lose one unit per component via $Q,D$. Each other triple covers $N[s]$ and a transversal off $s$. For $xzuw$ the loss in $K_2$ is at least one. In $K_1$ a remaining set gains $s$ off $Q$ if $s\notin Q$. Otherwise the remainder lies in $B-N(s)$, of size at most $\alpha(K_1)-2$ since $B$ misses $Q$ and loses a neighbour of $s$. Both cases pay the lower rank.

In the remaining pattern each shore supports its own component. Its two supported restrictions differ, since an identical restriction would give an independent top hit disjoint from both opposite rows by the two matching edges. Thus neither component is a singleton. On $K_1$ order the restrictions as $B,B'$ with $q\in B'-B$. They intersect by the unused-component argument, giving $c$. On $K_2$ a supported independent restriction $D$ omits some $r$ by connectedness and order at least two. Separation gives all remaining conditions of §1. This proves the strengthened Free conclusion.

Finally restrict $J$ and every row to the union of the lowers on this sign. Each vertex of a larger trace belongs to some lower since $b-2\ge1$. Induction of the graph creates no extra traces. The bipartite hit restricts and any independent outside hit on the restriction already works globally. Use no contacts on omitted labels to lift any solution. This proves the connectivity requirement separately for each relevant exterior and each full exterior. No induced-edge change is needed.

## 3. Two links can be removed in Sides

Let $M$ be $J$ with the four old link rows and matching. Take any independent $E=\{e,f\}\subseteq P$ hitting every near missing $A\cup D$ or $A'\cup D'$. Put
$$
 K=M-E,\qquad B=N_M(e)\cup N_M(f).
$$
The union lies in $K$. Suppose $B-\{a,c'\}$ is independent in $K$, relabelling a retained matching edge as needed. Then there is a triangle-free graph of order $N+1$ at cap $C$.

**Cap and private hits.** An independent set in $M$ takes at most two links. With zero or one it has size at most $b$ by the exterior bound and individual top hits. With two it has size at most $b+1$, and equality forces a mixed pair and a missed near by the shore tests. Hence $\alpha(K)\le b$. Every independent $b$-set $I$ in $K$ hits $B$ or it could gain both $e,f$. If $I\cap B=\{h\}$, then $(I-\{h\})\cup E$ attains $C$ in $M$. Its two links already occur in $I$. Thus $h$ cannot be a link, and cannot lie in either shore overlap because it would see a member of that mixed pair.

**Extension.** The set $T=B-\{a,c'\}$ still hits all these $I$. Otherwise the edge $ac'$ allows at most one hit in $B$, contradicting the private-hit rule. Add $z$ on $T$ to form $L$ of order $N-3$ and cap $b$. If at most one of $a,c'$ belongs to $B$, call that one $a$ after exchanging shores if necessary. When neither belongs either orientation works.

**Erasure.** For any $x\in T\cap A\cap A'$, deleting $zx$ preserves cap $b$. A violating set would require an independent $b$-set $I$ of $K$ with $I\cap T=\{x\}$. It misses $a$ since $ax$ is an edge. In the single-link case this contradicts the private-hit rule, proving the original erasure. When both deleted links belong to $B$, take $e\in E$ adjacent to $a$. Both $x,c'$ miss $e$ by triangle-freeness at $a$. These are the only possible hits of $I$ on $B$. Hence $I+e$ attains $C$ in $M$ and contains $x$, impossible since every such set uses one of $a,a'$. This proves the extra case. The proof concerns one erasure at a time.

**Four-cycle.** If $A\cap A'=\varnothing$, use $u=a,v=a'$ in $L$. The matching partners differ and $z$ misses $a$, so the closed neighbourhoods are disjoint. With an erasure use $u=z,v=x$ in $L-zx$. Triangle-freeness before erasure rules out common neighbours. In either graph attach a four-cycle with successive rows
$$
 \{u\},\quad\{v\},\quad N(u),\quad N(v).
$$
Each row is independent, and successive rows are disjoint. Either opposite pair covers a closed neighbourhood, leaving at most $b-1$ by possible insertion of its centre. This gives $N-3+4$ vertices at cap $b+1$. It keeps $K$ induced, hence $J[P-E]$. Preservation of the incidences of $e,f$ is not ensured.

**Class 6.** If the overlap is nonempty but misses $T$, take $x\in A\cap A'$. Then $x$ misses both $D$ rows by matching. It has no neighbour in $E$, since it is outside $B$ when in $K$ and $E$ is independent otherwise. In fact this last condition on an overlap point suffices without the condition on $B$. On the original $J$ use the edges and rows
$$
 01,02,03,14,25,36,45,46,\qquad
 (N_J(x),E-\{x\},A,A',\{x\},D',D).
$$
The graph on sites is triangle-free and all rows are independent. Edges at $0$ use avoidance of $E,A,A'$ by the neighbourhood. Edges at $4$ use the removal of $x$ and the matching exclusions. Edges $25,36$ are the old matched pairs. Every pair in §1 uses a top row except $04$, which covers $N_J[x]$. Triples $056,123,156,234$ contain a shore pair. Triples $126,135$ use the mixed-near hit by $E$, undamaged because a mixed near contains no such $x$. Thus even $x\in E$ works. This gives $N+1$ with $J$ induced.

**Consequences.** For the actual two contacts of $p$, independence and the mixed-near hit follow from the old side. Each edge of $K[B]$ has endpoints seeing opposite members of $E$, neither seeing both. It gives a pentagon through $e,p,f$ and conversely. The root cannot be an intermediate vertex. Hence unrestricted failure forces, for **each** retained matching edge, a pentagon avoiding **both** endpoints on this sign. The two pentagons need not be identical. Among at most two terminal exterior contacts at $p$, a marked one leaves a sign with at most one retained contact, covered by 18 §1 or the empty case. For the latter, if $P$ is empty use a seven-cycle. Otherwise any point meets the empty mixed family. Two bare contacts require the above avoidance on both signs in a failure, as well as the two distinct charges of 17 §3 under its genuine-host hypotheses. By the counting lemma of 17 §3 each contact covers at most three directions, consecutive when there are three. If exactly two directions remain after six covered positions on the eight-cycle, they are adjacent or antipodal, whereas one repeated charge can cover only a distance-three pair. With fewer covered positions a single charge covers too few. These deductions do not prove sufficiency in the remaining case.

For the common-point comparison invoked here, 18 §1 removes one label meeting all mixed nears. Its disjoint-pair four-cycle preserves the remainder. In the two-overlap branch, if both overlap points $x,y$ see the removed label $q$, keep $N(y)-\{q\}$ in one row and $\{y\}\cup(N(x)-(N(y)\cup\{q\}))$ in the other. The subtraction makes the latter independent. A missed top omitting $q$ gains $y$, and one using $q$ trades it for $x,y$, nonadjacent by triangle-freeness. With a non-neighbour use its closed neighbourhood split instead. These rows at the two ends of the added path, with the corresponding shore pairs and middle row $\{q\}$, preserve $M$ as claimed in that branch.

## 4. Witness and reproducible controls

A strict example for the **hypothesis** of the two-link test uses $b=4$, $P=\{0,\ldots,5\}$, only edges $01,23$, and digit strings for sets. Take
$$
 (A,A',D,D',E)=(024,15,04,135,12).
$$
All four tops contain $45$, and both shore unions cover all nears. The mixed nears are $024,135$, disjoint and each meeting $E$. In $K[B]$ the only edges form $0-a-c'-3$, with $a'$ isolated. No single link covers all edges. Removing $a,c'$ works. This example is abstract and makes no claim of failure of another repair.

Run `python3 -B rows.py` here. The script enumerates masks directly and builds the output graphs, generating independent sets by successively including or excluding each vertex. It uses no solver, saved search decisions or synthesis checker.

* For $|P|=5,b=4$ it checks every labelled triangle-free $J$ of cap at most $b$ and ordered choice of the three transversals and centres satisfying Free §1 with a shared neighbour of $q,c$. All 1,500 tuples give the direct output.
* For $|P|=3,4$ and $b=3$ it ranges over all labelled triangle-free $J$ of cap at most $b$, ordered rows with the link premises, and independent two-point sets meeting all mixed nears. There are 1,584 and 12,324 tuples. It checks private hits, both the single-link and matched-edge conditions in the displayed orientation, every qualifying erasure, and the class 6 trigger separately. At order four, 216 tuples pass the displayed matched-edge condition with no single-link cover. The final control checks the explicit six-point example. Counters for private hits and overlap points count occurrences, and `in-E` is a subcount of overlap choices in the class 6 branch.

These checks do not instantiate a good signing, certify the asymptotic constructions or constitute Lean verification.

## 5. Scope of the earlier comparisons in Free §3

The scope statements agree with the earlier reports at the pins in
[24's manifest](../24-synthesis/Sources.json).

* The obstruction in 13 concerns containing a **whole** closed
  neighbourhood in $X'\cup W$ for that fixed assignment. A partial
  union can work. In 16 Pivot §2 the closed neighbourhood lies in
  $U\cup W$. For the preliminary orders, a link on the opposite shore
  must have a signed contact outside the chosen shore on some sign.
  Otherwise both its signed rows would consist of marked common
  contacts with their respective missing partners. Each row is
  ambient-independent by K₄-freeness. On the chosen sign, take just
  the other row's points adjacent to a chosen-row point. They miss the
  chosen missing partner by K₄ exclusion and the retained partner on
  this sign by the opposite spoke colour there. Inserting the root and
  the link into a top forces a triangle using one contact of each
  colour, so this subset is a forbidden independent outside hit.
  A resulting outside point $q$ of $D'$ permits $U=N(q)$,
  $W=\{q\}\cup(A'-N(q))$, $Y=\{q\}\cup(D'-(A'\cup\{q\}))$
  with $T$ empty. The noncentre parts of $W,Y$ together hit tops,
  by $D'$ away from $q$ and $A'$ through $q$. The closed neighbourhood
  pays the lower and the anchor-near tests. Reversing the anchors
  preserves the tests avoiding $v$. This explains the four-order
  guarantee without assuming a solution at $v$.
* In 15 family I and six orders of II the projected-near obstruction
  is independent of $Y$. The other two orders of II use the two
  bulk-top hits when $Y$ is empty. These statements compare the
  hypotheses of the earlier examples. In particular, no conclusion
  about free $Y$ on the latter two follows from the empty-$Y$ argument.
* For the incidence statements take the finite local profiles of
  14 Contacts §§2–3 and 16 Contacts §2 as inputs under all four
  independent blockages. At 18 the free construction uses covers
  at **four distinct links**, one per row of $xzuw$. A missed lower
  could gain the four links safely if all common points were covered.
  At 19 a single exceptional uncovered common point sees only one
  link on at least one shore. Omitting that link leaves three safe
  insertions, so the missed lower must also block $p$. Missing its
  signed row precludes a bare conflict or a triangle by splitting.
  In the fixed-anchor construction at 18 the four rows come from
  only two links, so this argument does not pay its lower test.
  The finite profile classifications and the large earlier example
  families are not needed for the two new implications above.
