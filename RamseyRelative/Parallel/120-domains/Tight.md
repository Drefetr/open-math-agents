# 120 supplement VI · External witnesses at equality

**Paper result.** Under the tight exchange hypotheses below, every positive witness for a negative spoke from the reused label either conflicts with the fixed part of the exchanged tops or, for bipartite bases with a perfect matching, forces an odd cycle in the enlarged link (§2). For a matching only the first option survives. A witness for an incoming walk faces a related test with two distinct blocking triangles (§3). If it also supplies the witness at the reused label, the walk has a restricted entrance through the fixed part, a different private pin or an exit (§4). These are conditional exclusions of reuse.

## 1. Which equality is used

Use the ambient minimization of [Batches §5](Batches.md) in the both-signable first failure, with the direct pins and live projection of its §1. Write $v=v_*$ locally (not the original cycle vertex), $X$ for the safe $C$-set and $H_*$ for the bases of its violations on adding $v$. All these bases are second-only in $D$, with negative spokes from $v$ on the second full signing. Write $J$ for a nonempty batch of tips in $D$ of those edges, outside $X$ and missing $v$. All conflicts below use host marks.

Allow an initial payment $K_0\subseteq X$ as in Batches §5. Set $L=X\setminus K_0$ and $H=H_*[L]$, discarding isolates in the definition of $H$ only. We assume

* every violation on $L\cup J$ is a triangle $zab$ with $z\in J$, $ab\in H$, and both $za,zb$ second-negative,
* $|K_0|+\tau(H)=|J|+1$, where $\tau$ is minimum vertex cover size.

The first condition follows after the payments there if all remaining steps end at pins by $v$. The second uses **all** surviving bases, including those not witnessed by $J$. Equality for the witnessed subgraph suffices when it has the same cover number. We need no equality for a different minimization. The interesting case has at least one witnessed surviving base.

Let $P=V(H)$ and
$$
 B=(L\setminus P)\cup J\cup\{v\}.
$$
For every maximum independent set $I$ of $H$,
$$
 B\cup I\quad\text{is ambient-safe of size }C .
$$
Indeed $v$ misses $J$ and its only violations on $L$ use bases of $H$. Removing a minimum cover clears those and all violations involving $J$. The size follows by equality. Also $G[P]=H$, since all endpoints see $v$ and every edge between them would be a violation. Thus no two members of $I$ can participate together in a new triangle. This last fact is essential to the following projection.

## 2. Projecting every outsider against all the tops

Let $w$ be any vertex outside $B\cup P$. A conflict with $B$ means a bare contact in $B$ or an edge among the neighbours of $w$ in $B$. If there is none, put
$$
 F_w=\{a\in P: wa\text{ is bare or }N(w)\cap N(a)\cap B\ne\varnothing\}.
$$
Then
$$
 \alpha(H-F_w)<\alpha(H). \tag{1}
$$
Otherwise an entire top in §1 takes $w$. In particular $F_w$ must meet **every** maximum independent set. This uses the freedom to choose the cover after learning the witness.

If $w$ sees $v$, then $F_w=N(w)\cap P$ since $v\in B$. This set is independent by clique freedom. Suppose $H$ is bipartite. In each connected component, if all neighbours of $w$ there are on one shore, the opposite shore avoids them. To use this as a maximum set we require that **each component has a perfect matching**. Then either shore is maximum by counting the matched pairs. Consequently, under this matching hypothesis a witness without a conflict on $B$ must see opposite shores in one component. A shortest path between such contacts has odd length at least three, since adjacent contacts are impossible. Together with $w$ it gives an induced odd cycle of length at least five in $G[N(v)]$. Indeed a chord of the path or an internal contact of $w$ would shorten the choice. In particular a disjoint union of edges cannot supply this alternative. For unbalanced components use (1) directly.

By [README §2](README.md), every $a\in P$ requires some $w$ with $vw,aw$ positive in the original second full side. Every such $w$ lies outside $X$ by the allowed violations at $v$, and misses membership in $J$ since it sees $v$. Thus in the matching case **every one of these witnesses conflicts with $B$**. For each base the two lists of candidates satisfying this condition must be nonempty and disjoint by clique freedom. In particular reuse fails if even one endpoint lacks such a candidate. This condition involves neither the selected endpoint of its base nor a choice of smaller domain.

**Several candidates at once.** Let $W$ be any independent set outside $B\cup P$, for example any subset of the witnesses of one fixed spoke. Delete $R\subseteq B$ so that $(B\setminus R)\cup W$ is safe. Define $F$ as the union of the sets $F_w$ calculated with $B\setminus R$ in place of $B$. Then
$$
 |W|\le |R|+\alpha(H)-\alpha(H-F). \tag{2}
$$
Add a maximum independent set of $H-F$. There is no triangle using two members of $W$ or two chosen endpoints, and the remaining conflicts have all been tested. The cap gives (2). For a matching the difference counts exactly the pairs blocked at **both** ends. For witnesses of one spoke at $a$ the pair containing $a$ never counts, since they all miss its mate. If $m$ pairs remain, even deleting the entire fixed part needed for these conflicts must therefore cost at least $|W|-m+1$ positions. One may optimize $R$ jointly with the number of doubly blocked pairs.

## 3. Returning to an incoming walk

Now assume $H$ is a matching. Take $z\in J$ witnessing $ab\in H$ and choose the endpoint $a$ so $za$ is first-positive. Such an endpoint exists because $ab$ is first-negative. Each $w$ with $zw,aw$ second-positive lies outside $B\cup P$ by §1 and the negative-spoke condition on triangles through $J$. There is at least one by second-side criticality. For **every** such $w$ either it conflicts with $B$ or the following configuration is forced.

* There is a different pair $cd\in H$ not witnessed by $z$. Its two ends see $w$, and $w$ misses $v$ and every member of $J$ witnessing $cd$.
* There are distinct $g,h\in B\setminus\{v\}$ with triangles $wcg,wdh$. The cross contacts $gd,hc$ are absent.

Indeed (1) forces a doubly blocked pair. The mate $b$ is unavailable by the clique on $z,a,b,w$ that it would complete if adjacent to $w$. For $cd$ the common tips miss one another. Neither $wc$ nor $wd$ is bare, since $wcd$ is a triangle. Thus both blockers use triangles with the fixed part. A shared blocker or either cross contact creates a four-clique. In particular if $z$ serves all surviving pairs, **every** witness of either spoke must conflict with $B$. The same holds whenever $w$ sees $v$. The contact argument itself does not require the first sign on $za$.

There is an additional restriction from the original top. If $w\notin X$ it must also conflict with $X$. If it sees $v$ this requires a contact in $X\setminus N(v)$, since $G[N(v)]$ is triangle-free and every edge internal to the neighbourhood is marked. Thus a conflict using only newly inserted labels is insufficient. For a set of witnesses in $N(v)\setminus X$ even without independence, deleting their collective neighbours in $X\setminus N(v)$ suffices to insert all of them into $X$. Hence that neighbourhood has size at least the number inserted. This is a second simultaneous test independent of (2).
## 4. Where can the incoming walk start?

Use a closest completed pair as in [PrivateEnds §§1–2](PrivateEnds.md) for the terminal assertions only. Take $w\in D$ as in §3. At least one of $wa,wz$ is second-only, since $za$ is first-positive. For each such edge $e$ we have
$$
 e\longrightarrow za\longrightarrow ab.
$$
The first triangle has second minority $za$, and the second triangle has second minority $ab$. With two disputes the other dispute is the first minority, and with three the opposite signs are linked both ways. By PrivateEnds a walk enters $e$ from a second private pin. We now restrict that entrance without requiring the signings to agree anywhere on $D$.

Put $U=(B\cup P)\cap D$. Keep just disputed spokes $wd$ for $d\in U$ and all arcs between them. Compute the backward closure $Q_e$ of $e$ in this induced directed graph. In the **full** comparison graph one of the following must occur.

1. An incoming arc to $Q_e$ comes from outside this spoke set. It uses either a triangle through $w$ with a label outside $U\cup\{w\}$ or a disputed base between two labels of $U$.
2. A second private label other than $v$ pins a member of $Q_e$.
3. The label $v$ pins a member of $Q_e$.

Indeed follow the entering walk backwards to its first exit, or reach its private start. In case 1 a disputed base can come from a triangle whose third label is already on the exchange. The alternatives need not be exclusive. If case 1 is absent, the closure contains a source component of the full dispute graph. Choose a starting pin participating in a minimal family there by PrivateEnds §2.

**Shared positive witness.** Suppose $vw$ is positive on the second full side, so $w$ also witnesses $va$. Case 3 requires a first-only spoke $wd$ with
$$
 d\in (L\setminus P)\cap D,\qquad vd\text{ second-positive},\qquad d\not\sim P ,
$$
where the last condition means no neighbour in $P$. Indeed pinning forces both spokes at $v$ positive and the base negative. The tips in $J$ miss $v$ and the endpoints in $P$ have negative spokes. A neighbour in $P$ would make $vd$ participate in an old violation, impossible. In fact the possible $d$'s form an independent set by the same violation test. The triangle $vwd$ itself pays a conflict with $B$ in §2.

Consequently a return from $v$ inside this spoke set to a second-only $wa$ needs at least **three** steps. Consecutive spokes require adjacent other ends and every arc reverses the sign of a dispute. The distance is odd and cannot be one. More precisely let $M$ be the vertices of $U$ missing $v$. All neighbours of $w$ in $U$ seeing $v$ are mutually nonadjacent by clique freedom. Every odd walk between two of them therefore uses an edge internal to $M\cap N(w)$. So if this induced graph is edgeless, even arbitrarily long returns of this kind to $wa$ are excluded. For a second-only $wz$ the endpoint $z$ misses $v$, so one must use the actual backward closure instead. When both are second-only the test for $wa$ is compulsory independently of the entrance to $wz$.

**Two conflicts forced by a return.** For either possible $e$ the first step from $wd$ must use an edge $df$ with $f\in M\cap N(w)$, since $d$ sees $v$ and $w$. Thus the fixed part already contains the path $v,d,f$ in the link of $w$. For $e=wa$ we have more. The internal edge $gh$ of $M\cap N(w)$ just proved necessary belongs to $B$, since all endpoints in $P$ see $v$. So $vd$ and $gh$ are **disjoint** edges in the link on $B$. Even after deleting any single fixed label, $w$ still conflicts with the fixed part. Moreover take a shortest directed spoke path from this pin to $wa$. It has no repeated spoke, so its other ends give a simple odd path from $d$ to $a$ avoiding $v$. Adding $v$ closes an odd cycle of length at least five through $v$ in $G[N(w)]$, without any perfect matching assumption on that link. This cycle lies in the link of the external witness, whereas the cycle in §2 lies in the link of the reused label.

If $vw$ is absent, case 3 is impossible outright. If $vw$ is negative, case 3 instead needs a second-only spoke with a negative other spoke at $v$. This can include $wa$ itself, so the odd-walk conclusion is specific to positive sharing.

**Combined exclusion.** For a chosen first-positive $za$ on a surviving pair, start with every common positive neighbour of $z,a$ on the full second side. Reject candidates failing §3, including the original-top test when applicable. For candidates in $D$ require at least one of the three entrances for **each** second-only edge above, with case 3 restricted as proved. A candidate outside $D$ must be an actual wing witness as in Batches §5. If the list empties, reuse is impossible by criticality. For example, suppose all candidates are in $D$, all see $v$ positively, and $wa$ is second-only for each. If for each such $w$ the link of $w$ on $B$ has no two disjoint edges, the closure for $wa$ has no outside predecessor and no other private pin, then reuse is excluded even if the entire exchange cost is paid. This does not assume a bound on walk length.

### Allowing detours off the spokes

Here is a stronger test for shared positive $w$ and second-only $wa$. Allow **every** dispute on $U\cup\{w\}$, still taking arcs in the full comparison graph. Consider an entering walk to $wa$ from a second private pin. Suppose it stays in this enlarged set of disputes, starts at a pin by $v$, and there are no two disjoint edges in the link of $w$ on $B$. Then every shortest such walk has one of the following features.

* It enters a spoke from a disputed edge $zc$ where $z\in J$ witnesses a surviving base at $c\in P$.
* It passes between two spokes through a fully disputed triangle $wfg$ with the non-spoke edge $fg$ minority in both signings. If the first feature is absent and no such detour is possible on a base touching $P$, one must occur with $f,g\in B$ and $fg$ **second-only**.

A shortest such walk is a simple directed path. The only triangles on $U$ are the served triangles from §1. A non-spoke edge in a triangle with $w$ cannot be a surviving base, by the four-clique with $v$. Thus except for the first feature, any non-spoke edge immediately preceding a spoke has no triangle on $U$. It cannot be pinned by $v$ either, since its two ends see $w$ and $vw$ is present. Its predecessor must therefore be another spoke on the very same triangle. The two consecutive arcs are possible only for three disputes with the intermediate edge minority. This follows directly from the arc rule. The two spokes then have the same sign.

Consequently, absent the first feature, the path starts at a spoke $wd$ as above and projects to a simple path of other ends from $d$ to $a$ in the link of $w$. Each link edge represents either a direct step or a two-step detour. Its first edge $df$ lies in $B$ with $f$ missing $v$. Since $vd$ is also in the link on $B$, no edge internal to $M\cap N(w)$ can occur. Thus the projected path alternates between neighbours and non-neighbours of $v$, and has even length. The number of detours is odd by sign reversal.

For the sharper location, every edge in the link on $B$ must meet both $vd$ and $df$. There is no $vf$, so all these edges contain $d$. Assume no fully disputed triangle at $w$ with a minority base touching $P$ occurs on this domain. Then only the first link edge can represent a detour. Its base $df$ is second-only since $wd$ is first-only. This proves the sharper location under that condition.

In particular, if the first feature is impossible and there are no such minority-base detours anywhere, a different private start or a walk leaving $U\cup\{w\}$ is compulsory. This version permits disputed non-spoke edges and arbitrary direct steps. It can be used in the combined exclusion above by testing the backward closure on the enlarged set for outside predecessors and other private starts.

## 5. Boundary and controls

The argument does not force tightness or rule out every core conflict. Even with equality, a candidate may pay both contact tests and admit a walk through a different private pin or a disputed base outside the spoke set. A negative contact at $v$ can also permit immediate reuse. The general first-failure exclusion remains open. These are paper proofs, with no compiled Lean claim.

Run [tight.py](tight.py) from the repository root with assertions enabled.

~~~text
python -B RamseyRelative/Parallel/120-domains/tight.py
bipartite tests 1248 independent blockers 192
double blocker 8 tops, safe maximum 8
sign reversing arcs 36
~~~

The first check varies the six off-matching edges on two shores of size three with a fixed perfect matching. It tests every independent forbidden set against every maximum selection and checks the opposite-shore condition in one component. The last enumerates both split signs on a triangle and checks each directed arc and the two-step detour rule.

The middle control has three matching edges $01,23,45$. The reused label sees all six ends, one tip sees the first two pairs and the other sees the last two. Two fixed labels $g,h$ see $4,5$ respectively. The outsider sees $0$, the first tip, $4,5,g,h$. The script checks clique freedom, marks, all eight exchanged tops and all subsets for the safe maximum. The outsider avoids conflict on the fixed part but blocks both choices of the last pair. This shows the two distinct blocking triangles can occur at the cap. It is a local contact example with no first-failure or full-signing assertion.
