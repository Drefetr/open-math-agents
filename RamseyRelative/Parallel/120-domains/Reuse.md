# 120 supplement III · Reuse of a private witness

**Paper result.** In the [both-signable first failure](Wings.md), a private label cannot serve even one essential switched live pair in the fixed link of section 1 unless that pair extends to a matching of three constraints of its sign in the private link. Two essential pairs on opposite arms with the same endpoint in $T$ impose an additional test. In a common minimal link obstruction there must be an alternating closed walk at that endpoint and an alternating walk between the two old endpoints. Each must escape specified live selections, including their exchanges. Section 5 uses the cap to force a further live disputed pair away from the four tips when the foreign-arm projection satisfies the stated conditions. I do not obtain unconditional exclusion.

The distinction between a pin anywhere on a disagreement walk and an actual live pair at the pin matters. A walk can leave the arm. Even on an arm, liveness for one signing does not imply liveness after a different switch.

## 1. Which constraints can be tested together?

Use the comparison graph and a terminal switch of [PrivateEnds §§1–2](PrivateEnds.md), interchanging copies and signs if needed. Write $F$ for the **new** positive side restricted to $D$, with host bare edges retained. It is triangle-free and meets every triangle of $D$. Its extension by the site $h$ on $H$ has order $M(s)$ and independence number $s=C-3$. A live projection $S$ is a top of $F+h$ with $h$ omitted if present. For the path tests use the clean projections of [Wings §2](Wings.md). In particular the chosen negative pair lies in $S$, and $S$ contains no edge of $F$. The argument below works for all live projections.

Take an inclusion-minimal unsplittable family $\mathcal C$ after the switch. Suppose a private label $v_*$ pins an old positive base $ab$ now negative. Its two old spokes are negative. We consider pins whose triangle belongs to $\mathcal C$. We call the pair live here only when a top of this actual $F+h$ contains it. If the pin comes from the maximal intermediate graph of Wings §3, its displayed top is independent on the smaller first side. One must still check it on the terminal side before using it here. Switching the whole comparison base to the opposite signing is another valid nonextendible change whenever the minimum distance on $D$ is positive. This choice lets one use the opposite side's live sets directly.

Delete the pin triangle $\tau$ and solve the remaining family. Freeze all edges except the spokes at $v_*$. The residual constraints at $v_*$ form a graph on its spoke positions. Each edge is the base of a triangle through $v_*$ and has its frozen sign. It is triangle-free by clique exclusion. If $I$ is the set of positive spoke positions, the precise requirements are
$$
 I\text{ independent on positive edges},\qquad
 I\text{ a vertex cover of negative edges}.
$$
The residual problem is impossible, and it becomes possible on dropping $ab$. Thin it to an inclusion-minimal impossible link $L$. It still contains $ab$. The construction works in the root-freezing and root-reassignment versions of PrivateEnds. A positive edge inside $D$ belongs to $F$, since the entire base $D$ is fixed.

For two pins, keep the same $\mathcal C$ and delete their two triangles in turn. Consider the two sets of possible restrictions of the resulting solutions to the **nonspoke** edges. If these sets intersect, freeze a common restriction. Then deleting either edge separately solves the residual problem, so **every** minimal impossible sublink contains both. This is automatic for a family using only the one free private star. If the sets are disjoint, every pair of deletion solutions differs away from the star. A connected chain of changed nonspoke variables is not assumed. In separate families or separate switches the one-pin tests apply individually, and the common-link conclusions require a common instance.

## 2. A matching through the specified live pair

For every edge $ab$ of $L$ there are two vertex-disjoint edges of its sign disjoint from $\{a,b\}$. This assertion holds even in an unthinned impossible link.

Assume $ab$ negative. If the remaining negative edges outside $a,b$ have matching number at most one, they form a star, since pairwise intersecting edges without a common endpoint would give a triangle. If there are none, take $I=\{a,b\}$. Otherwise let $z$ be a centre. If $\{a,b,z\}$ contains no positive edge, it works. In the other case say $az$ is positive. Take
$$
 I=\{b,z\}\cup N_-(a),
$$
where $N_-$ denotes neighbours by negative edges. The full neighbourhood of $a$ is independent by triangle freedom and contains this set. All negative edges have been covered since those missing $a,b$ hit $z$. This contradiction proves the claim. Complement the spoke assignment and reverse signs for the other case.

In particular, if $ab$ is a live arm pin, a single extra star of negative constraints away from $a,b$ cannot sustain it. This tests the **fixed** link, including positions outside $D$. Missing signs on private edges cannot be filled in arbitrarily to get an exclusion.

## 3. Two pins and the alternating walks

An assignment is a Boolean value at each spoke position. Write $z^+$ for choosing $z$ and $z^-$ for omitting it. A positive edge $zw$ gives the two implications $z^+\to w^-$ and $w^+\to z^-$. A negative edge reverses the signs in these implications. All implications have their contrapositives. Walks of implications therefore alternate edge signs.

We use the following elementary property of a satisfiable set of these constraints. A list of requested literals is infeasible exactly when some requested literal reaches the complement of a requested literal, possibly its own. Indeed close the requests under implications. A clash there gives the indicated path by contraposition. If there is no clash, override any satisfying assignment on the forced variables by the closure. A falsified clause involving an overridden variable would have forced its other literal true. Clauses with no override were already satisfied.

First remove just a negative edge $ab$ from $L$. Every solution now omits both ends. Hence there are walks $a^+\leadsto a^-$ and $b^+\leadsto b^-$ avoiding that edge. Each is an odd closed walk starting and ending positive. Each has length at least five by triangle freedom and absence of loops. In particular the local reuse pattern at the end of PrivateEnds, whose private links are forests, cannot carry even one of these minimal obstructions on its displayed triangles.

**Shared endpoint.** Suppose $ta,tb$ are negative edges of the same $L$ with $t\in T$, $a\in O_u$ and $b\in O_x$. Remove both. In the remaining satisfiable system $t^+$ is impossible since it would pay for both. The literals $a^+,b^+$ are separately possible by minimality, since the undeleted one of the two clauses would require its other endpoint when $t$ is omitted. They are jointly impossible. Thus, avoiding **both** pins, we have
$$
 t^+\leadsto t^-,\qquad a^+\leadsto b^- .
$$
The second walk starts and ends positive, has odd length at least three since $a,b$ are neighbours of $t$ in the link, and can be reversed by contraposition. The first has length at least five. No claim of disjointness is needed.

In fact at most two negative edges can use a given position in $L$. Delete all the negative edges at that position. The position is forced out, and selecting every other endpoint is infeasible. By the literal property one or two of the requests already fail. Restoring just those clauses gives impossibility, so minimality proves the bound. The same holds for positive edges. Every position sees both signs, since a position with just one sign can satisfy all its incident edges by itself. Thus each sign graph in this minimal link is a union of paths and cycles. In particular two negative arm pins at $t$ exhaust its negative degree.

**Different endpoints.** If the two negative edges are disjoint, remove both. For each of the four choices of one end on each edge, there must be an implication from a chosen positive literal to the complement of a chosen one, by the same property. A walk from a literal to its own complement is permitted. Failure for even one choice excludes the proposed common obstruction.

## 4. Live projections and exchanges

Let $J$ be any positive-independent set of positions in $L$. For an implication walk from $i^+$ to $j^-$ with $i,j\in J$, at least one negative step has **both** ends outside $J$. Otherwise choosing exactly $J$ respects every implication of the walk, which is impossible. Equivalently, along a walk starting in $J$ each positive step leaves $J$ and the next negative step must return until the first escape. Each of the following choices is valid after restriction to the link positions.

* $T$, since it is independent in the host.
* A live projection for the same $F$, since it is independent on all positive bases within $D$.
* Any independent set in $F$, including subsets of the above or independent unions when available.

For example, the closed walk at a reused $t$ must contain a negative edge outside $T$, hence outside both arm links. It must also contain a negative edge missing each of the two live projections through $ta,tb$. These edges could be different. Even when the pins use different $T$ positions, apply the single-deletion walks at each one. In particular, if all negative edges in the link touch $T$, or if a live projection covers all negative edges, reuse is impossible. The same reasoning applies to the subgraph of steps lying on the specified implication walks.

There is a more selective test. Take two actual tops $A,B$ of $F+h$ through the respective pins. In the graph induced by their symmetric difference every connected component has equally many points of $A$ and $B$. Otherwise replacing the smaller shore by the larger improves a top. The intersection has no edges to the difference. Consequently all independent exchanges of whole components yield tops. Keep $h$ in this calculation until projecting.

For shared $t$, every exchanged top contains $t$. Thus to exclude a common obstruction it suffices that **one** exchanged projection meets all negative steps on the candidate closed walk at $t$. For the walk from $a$ to $b$ use exchanges containing both endpoints. Such an exchange exists unless $a,b$ lie on opposite shores of one component. A projection need not remain clean after exchanges. Only positive independence is used. The same test works for any one of the four choices in the disjoint case when both endpoints of the requested implication are included.

For clarity, whether a *fixed* walk can be covered this way is an exact Boolean test. Use one variable per component to choose its shore. Membership in the projection is constant true on the common old points, constant false outside the two tops and on positions outside $D$, and a literal elsewhere. Require membership of the two endpoints and add one disjunction of the two membership conditions for every negative step. Satisfiability excludes that walk. It does not exclude other walks automatically. One may instead cover all negative edges on any possible walk from the start literal to the target by taking edges reachable from the start whose head can reach the target. That sufficient test excludes all such walks at once.

## 5. Exclusions using the first-failure cap

The following tests depend on the actual orders and the host. They apply even when the two deletion solutions in §1 disagree away from the star. Take two clean tops for the **same** $F+h$, one through a negative arm pin at each arm. They can be the original tops of Wings §3 if their side is the one under test. Let $P_u,P_x$ denote the forced sets of Wings §1 (not the private sets), and let $A,B$ denote the two tops **including** the site when used.

**Separation required at every tip.** For every $t\in T$ put
$$
 Z(t)=P_u\cup P_x\cup(T\setminus\{t\}).
$$
One of the following must hold.

1. Some point of $Z(t)$ belongs to both tops.
2. A component of $(F+h)[A\mathbin{\triangle}B]$ meets $Z(t)$ on both shores.

Otherwise choose on each component a shore missing $Z(t)$. Project the exchanged top to $S$ and discard $t$ if present. The remaining selection misses both forced sets and all of $T$, so it takes both extra roots together with the three paid roots. Indeed there is no surviving link pair at either extra root, no crossing tip at $uy,xl$ and no tip at $ux$. If $h$ is used, $H$ is missed and the fourth paid root returns too. For $d=[h\text{ used}]$ this gives at least
$$
 s-d-1+5+d=C+1,
$$
impossible. The second alternative is an odd path between forbidden points in the exchange graph. This path uses positive side edges or site edges. It is different from the alternating walks of §3.

For example, suppose the same witness is charged on $ta,tb$, and each clean projection has only $t$ in $T$. Then the first alternative is impossible by cleanliness. There must be a path in the exchange graph joining an old forced contact of the opposite arm in the first top to one of the first arm in the second top (including the possible bare contact). Thus **reuse on such tops in separate components is impossible**. The conclusion concerns the components of the forced contacts, not necessarily those of $a,b$. For different tip endpoints the test still applies for every choice of the single point to discard.

**Test using the private label itself.** Write $W$ for its own six-vertex wing and $r,c$ for the corresponding root pair. A direct pin at each arm means $v_*$ misses both $u,x$ by clique freedom. Suppose the shared tip is $t$ and the spoke $cv_*$ is marked. For any exchanged top without $h$, with projection $S$, at least one of the following remains in $S'=S\setminus\{t\}$.

* A forced contact or a link pair at $r$.
* A bare neighbour of $v_*$, a common contact of $v_*,c$, or an edge in the link of $v_*$.

Indeed otherwise $S'$ takes $r,c,v_*$. The contacts of $c$ on $D$ are independent with marked spokes, and $rv_*$ is absent. This gives at least $s-1+3=q+1$ in the actual remainder $D+W$, contradicting its ambient cap. In particular on the clean top for the owner's arm with $T$-intersection $\{t\}$, the second bullet is compulsory if $h$ is absent. If $v_*$ has no positive contact to this projection on its **original** side, a bare neighbour is impossible. Each link pair in the second bullet is then a further old positive minority base at $v_*$, negative on the tested side, disjoint from $t$. Thus unless a common contact with $c$ remains, charging the two pins to the same star requires an additional disputed pair **inside the live selection**. No triangle in a minimal family is presumed to contain that further pair.

**A stronger exclusion on the foreign arm.** Call the pair $yv$ or $wl$ whose row does not contain $v_*$ the foreign paid pair. Its arm is the foreign arm. Suppose an exchanged projection $S$ has size $s$, avoids the foreign forced contacts and the bare contact $p$, and has $S\cap T\subseteq\{t\}$. Suppose also that $v_*$ sees no point of $S$ on the original positive side of its own remainder. If it directly pins a pair on each arm, then it must pin an additional old positive minority base in $S\setminus\{t\}$, disjoint from **all** of $T$. Here pinning the additional base means witnessing a disagreement as a minority, without any claim of minimality of that constraint.

Indeed, otherwise $v_*$ can be added to $S\setminus\{t\}$. There is no bare contact by hypothesis, and any triangle would give the additional base with two negative spokes. Now return **both** $u,x$ and the foreign paid pair. The private label misses both extra roots by clique freedom on the two pins. It lies outside the foreign row, so the foreign paid pair returns to the selection including it. The two extra roots return separately and together since $T,p$ are absent and $v_*$ is outside the ten. The only remaining possible mixed triangle on the old selection would use a foreign crossing tip, excluded by hypothesis. This gives at least $s-1+1+4=C+1$. This proof does not require $cv_*$ to be marked.

In particular, on a foreign clean top omitting $h$ and containing only the tip of its displayed pair in $T$, reuse as an available witness is impossible if all its disputed pairs on that top touch $T$. The condition on $p$ is automatic on the $u$ arm. This excludes reuse even if the two pin triangles belong to unrelated minimal families. A further base forced this way is itself live on the same selection, so the obstruction cannot be supplied solely by off-selection walks.

**Exact exchange test for larger returns.** For each fixed $d$ and each choice of $m$ labels to discard from $D$ (discard them if present), take any ambient-safe set of $2+d+m$ labels in $W$. Equivalently for a full-host test take $4+d+m$ ambient-safe labels outside $D$. Require site membership $d$ and solve on the component variables of §4. Forbid every retained projection vertex creating a bare edge with a returning label or completing a triangle with two returning labels. Forbid the joint retention of any pair completing a triangle with one returning label. All are unit or binary clauses. The projection itself is ambient-safe. Satisfiability therefore gives at least $q+1$ or $C+1$ respectively, impossible. The clauses are exact for this fixed restoration choice. They do not assert that all possible exchanges or restorations reduce to one choice. For different arm tips one may for example discard both and test a quartet in the wing when $d=0$.

## 6. Boundary

These deductions exclude a shared private witness supported just by the two arm pairs and exclude reuse when the required exchange obstruction fails. They also give joint restrictions when other triangles participate. They do not show that the alternating walks and all exchange obstructions are incompatible. In particular two terminal families may force different assignments off the star, a private pin may be remote from the live pair, and tops of different sides cannot automatically be exchanged. The general no-reuse statement in a first failure is still open here. These are paper deductions, with no compiled Lean claim.

## 7. Local control

Run from the repository root with assertions enabled.

~~~text
python -B RamseyRelative/Parallel/120-domains/reuse.py
minimal link 10 constraints, both pins, both walks
local exchanges 8 containing both pins 2
~~~

[reuse.py](reuse.py) uses two pentagons $taijbt$ and $tkmnot$ meeting at $t$. The two incident bases $ta,tb$ are initially positive with a solution omitting $t,a,b$. Switching them negative gives a minimal impossible signed link. The second pentagon forces $t$ out, while $aijb$ prevents taking both other ends. The script checks all subsets of the nine positions, every single deletion and the matching test through every edge. Adding two leaves to the local positive graph gives two maximum independent sets whose component exchanges include both pins together. The leaves are outside the link. This shows why minimality and local maximum-set exchange alone do not forbid reuse. The control has no full wings or first-failure cap and does not claim to be a Ramsey extremizer.
