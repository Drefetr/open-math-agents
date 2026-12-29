# 44 · Three edits are necessary even with one common link

**No.** There are genuine three-deletion walks where the two-old-pair conclusion fails on both signs of every terminal signing. The exact price is **three**. One may give all three roots the **same nine marked neighbours and the same ten clauses** of 31.

## Theorem and scope

Prescribe any three of the links classified in [Links](Links.md), on possibly overlapping labels, subject only to the following local compatibility rules.

* In the union, signs agree on repeated edges. The induced graph on each support is exactly its specified link.
* The union is K₄-free and its signing splits all triangles.

For all sufficiently large exact safe caps $C$ there is a finite K₄-free noncolourable host with three independent roots $a,b,c$. Every adaptive route deletes exactly these roots and stops. Every good signing on the common remainder $F$ induces the prescribed links up to simultaneous inversion. For **each** of its sides $H$, of order $N=|F|$,

* an induced extension by two exists, with the same two rows on all sides,
* every triangle-free extension with independence at most $C$ and at most two changed unordered pairs of $F$ has at most two new vertices,
* three specified old **bare erasures** give gain three, keeping the pair, again simultaneously.

Marking is frozen in the host. A safe set avoids every bare edge and every triangle. All new edges are free, including those between new vertices. The lower bound allows arbitrary final rows and any combination of insertions and erasures, with no intermediate rank test. This is a paper construction with finite local checks, without a Lean claim.

Replace each free label of [36, Walk](../36-synthesis/Walk.md) by a **pair of labels**. To use the pair a row will normally have to take all four corresponding class points. This prevents two cross erasures from combining the free rows. For every other matched pair three private vertices defeat the two cross erasures. Only one layer has to resist a single internal edit. This asymmetry lets the other supply all the private triples.

## 1. Inputs and core

Use the following paper results at the indicated pins.

* [Forced §1](../../DegreeThree/Forced.md) gives distant positive and negative signal senders. Use endpoint distance at least four.
* [31, first note §§2–6](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md) and [31, Two §§2–7](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/Two.md) give two ways of attaching private vertices to one marked core. We specify the parameter choices and properties used below.
* [32 §§1,5](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md) gives the simultaneous rank test. We use direct counts for attainment.

Start with the prescribed union and a fresh reference edge. For each distinct union edge attach **three** separate senders to that reference requiring its relative sign. All private interiors are disjoint. A clique using a private point is confined to its sender by signal separation. The prescribed signing extends simultaneously off the roots. In every good signing off the roots each prescribed edge has at least three distinct common neighbours with both legs of the opposite sign. Flipping that edge within any one sender must spoil a triangle, and the third vertex is internal.

Cone $a$ over just its support. Delete edges in no triangle at this stage. Write $Q$ for this core and $L=Q-a$ for its old part, also using the names for their vertex sets. There is no K₄. The induced link at $a$ is unchanged. The graph $Q$ is noncolourable by the full formula, and $L$ is colourable. All signal constraints persist since a colouring can always be extended to edges in no triangle. Coning either remaining support in place of the first has the same properties.

This is an admissible input to both constructions of 31. The only uses of the particular pentagons in their extension obstructions are inconsistency (every independent link row misses an opposite edge) and opposite centres for critical edges. Both hold here for every signing.

## 2. Two layers of equal rank

Attach the **first note** of 31 to $Q$ once, and **Two** once, independently. Use all selector, group, pattern and switch vertices in the respective definitions, including the guards of Two. There are no edges between private parts. In Two ensure at least 64 ordinary coordinates apart from the triggers, if necessary by enlarging the sender core. Take every switch class larger than the nonswitch order of its own construction plus 10. Choose the initial ranks equal to some $k_0$ by increasing a switch of Two first if needed and then the common shore size of a switch in the first note. Fix these initial parameters. Denote the private part of the first by $P_0$.

Let $n$ be a sufficiently large multiple of 64. The following changes give layers $Y_0,Y_1$ of common rank $k=k_0+12n$.

1. In $Y_0$ take $P_0$ and $n$ separate copies of the independent blowup of $J$ with **three vertices per class**, with no edges to one another or to the earlier graph. Here $J$ is the graph on $\mathbb Z/13$ of differences $\pm1,\pm5$, as in Two. Each copy contributes 12.
2. In $Y_1$ take the private part of Two, increasing each class size at 64 fixed ordinary nontrigger switches by $3n/64$. This increases rank by $12n$. All nonswitch data stay fixed.

Here are the precise consequences used. A private top means a **host-independent** $k$-set inside $Y_i$.

* Each $Y_i\cup Q$ has safe cap $k$. All edges outside $Q$ in these layers are bare. Every private point lies on a private top. In the first note use full shores, all extras, all markers and a member per internal pair in the full pattern. For proper patterns take the selected shores, allowed extras, a maximum on the allowed selector points, and the entire active pattern set. Singleton patterns cover selector points. For Two include all active guards as well, and use nonmixed switch tops. To include a specified guard take its regular states and, at each special coordinate, a nonmixed top containing its specified index. Every index occurs on such a top. Triggers ensure a proper pattern. These choices give the counts in Two §4. The proper and full pattern choices also cover every pattern vertex, group member and switch class. In particular **any tuple** of nonmixed tops on the 64 switches can be completed to a private top, for example by setting a trigger to state zero.
* For the private tops just described, every $v\in L$ has a bare neighbour in the top. Use its marker in the full pattern or its assigned pattern point in a proper one.
* In the unedited $H[Y_i\cup L]$ every independent row misses an independent $k$-set, by the first note §4 and Two §5. Take products on the added copies, where every independent projection misses a four-set of indices. The responses use at most one core point, except for two ends of a missed opposite edge of the link at $a$. The only independence requirement on two core points of the proposed row in these proofs is the link test. Consequently the conclusion persists under arbitrary internal changes in $L$ preserving that link, provided the row is independent after the changes.
* In layer zero it also persists under one erasure between $L$ and $Y_0$ alone. In the first note §4 the only use of a core-to-private edge to exclude a substituted $v$ from the row is when the row contains **both** $p_v$ and the point assigned to $v$ in the active pattern. At least one adjacency survives. The disjoint sets themselves survive an erasure.
* Layer one has the stronger property under **any single internal edit** of $Y_1\cup L$ leaving a triangle-free graph, provided no edge of the first link is changed. For an erasure the row spans at most one original edge and still misses an opposite link edge. Apply Two §5. For an insertion the row was independent before it. Use Two §6's disjoint maximum with every pair having a common neighbour within this layer and $L$. No legal insertion can destroy it. We only invoke this for one internal edit, so an erasure elsewhere cannot have removed such a path.

## 3. Assigning private tops to pairs of labels

Take $15n$ auxiliary pairs of labels. Each pair $s$ receives one private top $T_{i,s}$ in each $Y_i$, shared by its two labels. For either layer we require
$$
 \#\{s:T_{i,s}\cap A\ne\varnothing\}\ \ge\ |A|                  \tag{1}
$$
for every independent $A\subseteq Y_i$. We also require every point to occur in at least three pairs. The following choices prove (1) even after the specified erasures in §8.

**Layer zero.** Assign 15 pairs to each added copy, three pairs for each index $h=0,1,2,3,4$. On its own copy take all vertices of the four classes in row $h$ below. On every other copy use row $D$.

| Row | Indices |
|---|---|
| 0 | 0, 7, 9, 11 |
| 1 | 1, 5, 8, 12 |
| 2 | 2, 6, 8, 12 |
| 3 | 3, 6, 10, 12 |
| 4 | 4, 6, 8, 10 |
| $D$ | 5, 7, 9, 11 |

These are independent four-sets. For any independent index set $S$ avoiding $D$, at least $|S|$ of the first five rows meet $S$ (finite check below). Each of the first five indices occurs only in its own row, never in $D$. Thus each auxiliary pair has a class of three vertices occurring **precisely in the three pairs** of its copy and index.

For each point of $P_0$ dedicate a different copy and let all 15 of its pairs take the same private maximum through that point in $P_0$. Complete the rest arbitrarily by such maxima. If $A$ meets a default row in any copy then at least $15(n-1)$ pairs are hit, enough since $|A|\le12n+|P_0|$. Otherwise on each copy the local check pays for its selected vertices (at most three per occupied class). Each selected point of $P_0$ makes its dedicated copy hit all 15 pairs, leaving at least three spare there. This argument permits any subset in $P_0$.

**Layer one.** Write $d$ for the fixed number of private vertices outside the enlarged switches, and $w$ for the sum of the 64 initial class sizes (one size per enlarged switch). Reserve $d(d+3)$ pairs giving each of those $d$ points at least $d+3$ occurrences. For the rest cycle evenly through the $25^{64}$ tuples of nonmixed tops, each extended as above. Each occupied switch hits at least one of 25 choices. Thus if $r>0$ of the enlarged switches are occupied, at least
$$
       (15n-d(d+3)-25^{64})\left(1-(24/25)^r\right)
$$
pairs are hit, using complete cycles only. This exceeds $12nr/64+4w+d$ for all sufficiently large $n$, since $15(1-(24/25)^{64})>12$ and the function of $r$ is concave with value zero at zero. The latter upper bound on $|A|$ holds whenever each enlarged switch contributes at most four times its class size, even if a support changes. For $r=0$ the reserve suffices. Every enlarged class occurs at least three times for large $n$.

One can take the first multiple of 64 with enough copies, $15(n-1)\ge12n+|P_0|$, $15n\ge k+8$, and the displayed lower bound greater than $12nr/64+4w+d+3$ at each integer $1\le r\le64$.

## 4. The outer graph, cap and route

Add **two free pairs** of labels. Also allow any number of single labels. All labels are distinct. With $m$ labels in all, make two independent classes $U_0,U_1$ with points $u_{i,t}$ for every label $t$. For cross edges the blocks are the two free pairs and **singletons everywhere else**, even at the ends of an auxiliary pair. Join across classes exactly at different blocks.

* Make a target $z_t$ for every label. Its class contacts are $u_{0,t},u_{1,t}$. Among targets put precisely the matching on the auxiliary and free pairs.
* Give $u_{i,t}$ as further neighbours $B_{i,t}\subset Y_{1-i}$, the private top prescribed in the opposite layer for the auxiliary pair of $t$, or a fixed default private top of that layer for all other labels. Use §2's choices throughout. **For the default in $Y_0$ use row $D$ on every added copy**, with the full pattern on $P_0$. Thus even after including the nonauxiliary labels the only class neighbours of a vertex of index $h<5$ in an added copy are the six points of $U_1$ for its three pairs.
* Add $b,c$, coning their respective supports in $L$. Assign each a different free pair $D'$ and give it the four class contacts over $D'$. The three roots are mutually nonadjacent.
* To specify the single labels, let $h$ be the order before adding any of them. Give each root $10h$ fresh single labels, joining it to their targets only among the new vertices. Additional blank single labels are allowed. Each increases $m$ and the cap below by one while leaving all inner parameters and the root degree advantage unchanged.

These are all the edges. All new edges apart from the cones are bare. Opposite class points sharing a target or a root are nonadjacent. Class points miss $L$, and cross neighbours have disjoint private lists. Targets at the roots use labels different from the four free labels. The complete list of triangles therefore consists of those in $L$ and the three coned links. In particular the graph is K₄-free.

Set $C=m+k$. In a safe set meeting only class $U_i$ among the two classes, count class points and selected targets against their labels. Each selected target costs a missing point. By (1) at least $|A|$ auxiliary pairs have both class points missing for $A$ the selection in $Y_{1-i}$. At most one target is selected per pair, so one label per such pair remains to pay for $A$. Each selected $b,c$ similarly costs both labels of its free pair with at most one used by a target. The remaining part $Y_i\cup Q$ contributes at most $k$. When both classes or neither occur, there are at most four class points and the bound is
$$
           4+(m-15n-2)+2k+2\le C .
$$
The two inner counts can double-count core points. A class and a private top in its own layer attain $C$ independently. The same count proves **gain two** using the two free rows, with no new edge and with no cone or target contacts on those two new vertices. Indeed an independent old set in a side is safe, and the counts for $b,c$ only needed the four class contacts. This also verifies the near test when both new vertices occur.

All live points lie in $L$ and the remaining roots. Each remaining root is live by minimising a noncolourable witness on it and $L$ since $L$ alone is colourable. Every nonroot live point has marked degree into the live set and bare degree into the current remainder at most $h$. The remaining roots each have bare degree at least $10h$. Hence both maximisations $2d_m+4d_b$ (payment) and $3d_m+2d_b$ (equivalent to minimising adaptive score) strictly prefer roots, as in 31 §5. With two or three roots remaining the first maximum-payment trial fails to give colourability. It consumes **no deletion**. The adaptive minimum then deletes one root and recursion continues. With one root the payment trial succeeds and stops. This is precisely the recursion of [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean), with the live-witness size and energy floors there for any admissible floor inputs. The terminal graph on $F$ retains all ambient markings. Its good signings exist and restrict to the sender prescriptions, since no other terminal triangle was created.

## 5. Both classes are compulsory after up to two edits

Fix a sign and signing. Let $K$ be **one final graph on the old labels**, at most two toggles from $H$. Discard choices with a triangle or an independent $(C+1)$-set. In any successful extension each row $R$ is independent in $K$ and hits every independent $C$-set (top) there. Two rows with a common contact cannot be joined and must hit every independent $(C-1)$-set (near) jointly.

**Immutable pairs and protected sets.** No prescribed link edge can be inserted, by its three centres. None can be erased either. For $xy$ erased use a centre $v$ of opposite legs and the triangle selector for $xyv$ in either layer. In the full pattern take the leaf for that triangle, compatible internal choices, markers outside the triangle, the three triangle vertices, all extras, and full switch choices. Include the isolated selector points in Two and arbitrary full independent choices in the additional copies of layer zero. This is the selector witness of 31 §6 and Two §6 of size $k+1$ with sole old side edge $xy$. Complete by $U_i$ in that layer. Taking different centres in the two layers gives two $(C+1)$-sets intersecting just in $x,y$. No one additional insertion distinct from $xy$ destroys both. This argument concerns the final old graph alone.

No insertion within $U_i$ or between $U_i$ and $Y_i$ is possible. Two class points share many opposite class neighbours. Each $y\in Y_i$ sees at least six opposite class points at auxiliary labels, of which at most one fails to see a given $u_{i,t}$. At least two paths survive the test for a potential insertion even allowing one erasure. Thus whenever the original incidences of $u_{j,t}$ with $B_{j,t}$ are intact, $U_{1-j}\cup B_{j,t}$ is still a top. Pairs within $B_{j,t}$ share that class neighbour.

No incidence $u_{i,t}z_t$ can be erased. Otherwise $U_i\cup B_{1-i,t}\cup\{z_t\}$ has size $C+1$. A companion insertion cannot spoil its first two parts by the preceding argument. From $z_t$ to $B_{1-i,t}$ or to a class point outside the block of $t$, the common neighbour $u_{1-i,t}$ persists. Within a free block the other class point in $U_i$ shares the other target with $z_t$. These exhaust distinct possible insertions.

**At least one class.** Write $A_i=U_i\cup Y_i\cup L$. If the only changes inside $A_i$ are internal to $L$, then §2 forces a contact in $U_i$. Indeed otherwise the disjoint response in $Y_i\cup L$ together with the entire class would be a missed top. If neither class is forced this way there must be one edit in each $A_i$ outside $L$-internal pairs, using both edits. In $A_1$ a change within $Y_1\cup L$ still forces $U_1$ by the stronger response. The only other possibility there is an insertion $u_{1,t}v$ with $v\in L$. By §2 some $y\in B_{1,t}$ sees $v$. The second edit must erase $u_{1,t}y$ or $vy$. The former is outside both $A_i$ and the latter leaves layer zero forcing by its single-erasure property. This proves at least one contact.

**The other class.** If a row misses $U_i$, every contact $u_{j,t}$ in the opposite class must have lost an incidence to $B_{j,t}$, or it would exclude that whole private top from the row and $U_i\cup B_{j,t}$ would be missed. Such an erasure is outside both $A_i$. There must also be an effective edit inside $A_i$ to avoid the original response, so the opposite projection consists of one label $t$. The other layer $Y_j\cup L$ is unchanged (an edit internal to $L$ would not help). Use its disjoint response together with $U_j-\{u_{j,t}\}$ and $z_t$. This is a missed top since the target incidence survives and neither edit changes this set. Thus both projections are nonempty.

## 6. Singleton projections

Write $P_i=\{t:u_{i,t}\in R\}$. Call an erased cross edge **used** by the row if its two endpoints occur there. Each pair in $P_0\times P_1$ in different blocks uses its own erasure.

Suppose $P_i=\{t\}$, $s\in P_j$, $j=1-i$. Try the top
$$
      (U_i-\{u_{i,t}\})\ \cup\ B_{j,s}\ \cup\ \{z_t\}.           \tag{2}
$$
It is missed and independent unless an incidence from $u_{j,s}$ to its private list was erased or an insertion joined $z_t$ into the other two parts. In the latter case an insertion into $U_i$ outside the block requires erasing the corresponding cross edge from $u_{j,t}$, which is **not used** by this row. Insertion into the free mate's class point requires erasing the matched target edge, by the mate's target and §5. This spends both edits, uses no cross erasure, and can spoil (2) only on that one side (the inserted class endpoint belongs to only one class). If $s$ is in the block of $t$, then $B_{j,s}=B_{j,t}$ and even insertion into the private list requires an erasure from $u_{j,t}$ to that list.

It follows that a row using a cross erasure cannot have a singleton projection.

* With two used erasures (2) works. With one, if some $s$ is in the block of $t$, the only possible disruption with one remaining edit is a list erasure. Then both edits are outside $Y_i\cup L$ and the disjoint response there replaces the list in (2).
* Otherwise the opposite projection is a singleton too. The two tests (2) are on disjoint sets since the labels differ. One insertion cannot affect both, and one list erasure affects only its own direction. The used erasure itself disrupts neither.

With no used cross erasure both projections lie in one block. They cannot both be singletons. Indeed the special mate insertion can only disrupt one direction. In every other case disrupting each direction requires an erasure from the opposite class to its private list or to $U_i$ outside the block, as above. For the cross-edge possibility the erased edge runs from a block label to a point outside the block, so the other direction cannot use the same erasure. Both edits would be erasures external to both inner layers. Replace the list in (2) by the disjoint response again.

Consequently a row using no cross erasure occupies at least three of the four class points of a free block. Two such rows in the same block share at least two contacts. For each shared $u_{j,t}$ the original neighbourhood contains the near
$$
      (U_i-\text{both points of that block})\ \cup\
                  B_{j,t}\ \cup\ \{z_t\}.                       \tag{3}
$$
If all incidences from that contact to (3) survive, this near is independent by triangle-freeness and is missed by both rows. So each shared contact requires an erasure to (3). They are distinct since (3) excludes the block's class points. With two erasures of this form both inner responses are intact, ruling out every singleton by (2). Two full rows share four contacts, impossible.

## 7. Two cross erasures and the private triples

Consider now a row using a cross erasure. Both projection sizes are at least two. Any $2\times2$ subrectangle with at most one used erasure has at least three pairs in common blocks. Those three force all four labels into a single free block. Hence if a row uses any erasure, it uses both, by taking a rectangle containing that pair. There are now no other edits.

A projection of size two must be a matched pair of labels. Otherwise replace its two missing class points by the two targets and add the private top from any opposite contact. This gives a missed top. **A two-label projection consisting of an auxiliary pair on $U_1$ is impossible.** Take its three pairs from §3 with six labels total. Use

* all of $U_1$ except those six labels,
* the three corresponding vertices in the designated class of the added copy in $Y_0$,
* one target per omitted pair avoiding the row, possible since the two targets are adjacent,
* the private top in $Y_1$ from any row contact in $U_0$.

This is a top of size $m-6+3+3+k=C$. The three vertices have class contacts only at those six labels, and are excluded from the row by its auxiliary projection. Targets see no private vertex. The top is missed. This is where the two cross erasures of Walk §5 lose their effect.

For completeness classify the remaining rectangles. If one projection has at least three labels, each opposite label costs at least one erasure, so the opposite projection has exactly two. The larger has exactly three, with two in the same block as each opposite label. Hence these are a full free pair on one side and that pair plus one outsider on the other. In size $2\times2$, the $U_1$ projection must be free by the previous paragraph. Each outsider opposite costs two erasures, so the matched $U_0$ pair must be that same free pair. Thus every row actually using cross erasures takes a free block in full and one outsider on one side.

For the fixed two erasures this last possibility has only one orientation and one block. The two erased edges join one outsider to both points of that block on the other side. Two rows of this type, or one and any row confined to that block, share a contact there with intact incidences to (3). Indeed only the two points opposite the outsider lost incidences and a confined row with no used cross must be full by (2) with the intact inner responses. So again at most one row per free block is possible.

This injects the new vertices into the two free pairs. Every exclusion used a missed top, an old overshoot, a triangle or a missed near of **intersecting** rows. Thus one never reaches a candidate triple needing the lower test. No near was required to extend to a top. This proves the lower bound for fully reselected rows, including repetitions and every triangle-free graph among the new vertices.

## 8. Three erasures suffice

In the first note's original part of $Y_0$ erase a single switch edge and put both ends in a third row. At one of the enlarged ordinary switches of $Y_1$ take one representative in each of the six classes
$$
                  1,4,7,8,10,11 .
$$
Erase the two edges of these representatives, $78$ and $(10,11)$, and include all six in the same third row. Keep the original two free rows, with no edges among the three. All rows are independent after the edits.

On $Y_i\cup L$ independence is still at most $k$ and drops to at most $k-1$ when the third row is avoided. In layer zero a set using both ends of the erased edge has only those two points in its switch and loses by the size choice. Every old maximum took a full shore, hence a row point. In layer one an independent set using an erased pair has at most $3w'+3$ points in that switch of class size $w'$. Remove one representative per used erased pair, keeping a representative whose class contained just that one point because its opposite was present. What remains occupies at most four classes. Adding back at most two gives the bound. The margin in §2 more than pays this loss against the nonswitch order. An old maximum uses a full nonmixed top in that ordinary switch by Two §4, hit by the six representatives. This also shows the switch-size bound needed for (1).

Repeat the count of §4 on the **edited** graph. In the single-class case use (1) for the opposite private layer and $k-\mathbf1_{\text{third selected}}$ in the active layer with $L$. Each selected free row still costs an unused label of its own pair. With both classes or neither, even
$$
              4+(m-15n-2)+2k+3\le C .
$$
Thus every subset of the three new vertices is paid on one graph, including the independent triple. This proves the upper bound without assigning safety to any newly independent set.

## 9. Verification, provenance and hand-off

The refreshed source was the reference `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b` on `research/rr-36-synthesis`, with no intervening changes. Direct Git transport failed TLS verification. The isolated sparse checkout was populated through the GitHub connector, checking blob, tree and commit IDs. The destination `research/rr-44-links` was absent at inspection. The earlier inputs are separate commits. Besides the above pins, see [19 §§1–4](https://github.com/Drefetr/open-math-agents/blob/2564b22e1ba4a211bc38826645fd543697115336/RamseyRelative/Parallel/19-spoke/README.md), [31 §1](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md), [32, Small](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/Small.md), [Joint §3](../../Traces/Joint.md), [Screen](../../Traces/Screen.md) and [Debt](../24-synthesis/Debt.md).

**Paper and finite evidence.** The exhaustion of possible links is on paper in [Links](Links.md), as are the host, walk and universal edit lower bound here. Neither the senders nor the very large host are generated numerically. The only finite lemmas needed by the construction concern the 13-vertex switch and the small table of §3. [check.py](check.py) reconstructs the full switch calculation of Two, tests every independent subset for §3, and emits the explicit assignment certificate [Rows.txt](Rows.txt). [verify.py](verify.py) independently checks the certificate using literal clauses and bitsets of complete truth words, reconstructs the switch by cyclic shifts and finds actual injections for the local counts. The negative decisions are exhaustive without solver calls, cutoffs or sampling. The absence of triple repairs is proved by the case split, independent of any search. There is no new kernel-checked result.

From the repository root with Bash, coreutils and standard-library Python (tested on 3.12.16), run

```bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd RamseyRelative/Parallel/44-links
tmp=$(mktemp -d)
ulimit -v 262144
ulimit -t 20
timeout 30 python3 -B verify.py
timeout 30 python3 -B check.py > "$tmp/check"
diff -u Checks.txt "$tmp/check"
timeout 30 python3 -B check.py --rows > "$tmp/rows"
diff -u Rows.txt "$tmp/rows"
```

The limits are 256 MiB virtual memory, 20 CPU seconds and 30 wall seconds per Python process. [Checks.txt](Checks.txt) gives the summary. Independent replay prints

```text
verified 144 full words and private lists, 220 re-signings
verified 8192 switch masks, 76 local matchings, strict endpoint margin
```

The original verifier of Two was also replayed against its pinned SwitchProof.json and matched SwitchChecks.txt. To repeat that additional check with the pinned commit available locally, from the repository root use

```bash
set -euo pipefail
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
p=RamseyRelative/Parallel/31-exchange
for f in verify_switches.py SwitchProof.json SwitchChecks.txt; do
  git show "dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500:$p/$f" > "$tmp/$f"
done
(ulimit -v 262144; ulimit -t 20; timeout 30 python3 -B "$tmp/verify_switches.py") > "$tmp/result"
diff -u "$tmp/SwitchChecks.txt" "$tmp/result"
```

**To synthesis.** Replace the proposed two-pair implication by the exact lower example of §§1–8, including when all links coincide, and retain the sufficient joint bare-contact and pair tests of [Links §§2–4](Links.md). The first open budget question is whether three always suffice under the same hypotheses. More broadly the construction gives the unrestricted comparison on these examples. It leaves the general Ramsey-relative bridge open and changes no endpoint.
