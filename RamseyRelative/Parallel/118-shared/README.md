# 118 · Shared tips and surviving witnesses

**Three shared tips are excluded.** The [singleton return](#singleton-return-on-the-common-exterior) replaces one exterior label by three sites and yields a net two-vertex gain at cap $C-3$. It works even when both arms resist support pruning on the same graph.

**Additional paper result.** In the exceptional mixed case, every cut described below on **each** arm has a nonempty set of surviving supported edges, even after repeated witness deletions from either end. Each surviving edge requires an odd cycle or a second surviving edge joined to it by an odd path in the appropriate link at **each** endpoint. In particular, if the relevant links are bipartite, the surviving edges contain an even cycle. A cut passing the deletion test gives a two-vertex return. The test strictly strengthens the two ordinary path requirements on local hosts for all three positive overlap sizes.

## Domain and first test

Use the minimum-marked first failure at $n=M(C)+1$, with smaller-cap order bounds only. Assume the mixed reciprocal six-root setting and the exceptional five-tip rows of [MixedRows §§2,6](../../JointRepair/MixedRows.md) and [Twenty §§1–3](../../JointRepair/Twenty.md). In particular $\Delta_3=13$, the roots in order $x,u,y,v,w,l$ are safe around $a$, and $D$ outside the two nines has size $n-15$. All claims apply for **every** choice of minimum rows giving these hypotheses, with its own $D$. Never combine witnesses from different choices. The background comparison and its limitations are in [111](../111-synthesis/README.md).

Use [Bare §§1–2](../../JointRepair/Bare.md) notation. In $D$, $T=T_{ux}\cap D$ has four points, $H=T_{vw}\cap D$, $J=T\cap H$, $Q=T\setminus J$, $R=D\setminus(T\cup\{p\})$, $H_0=H\cap R$. The bare edge $up$ has $p\in H$, $xp$ absent. For $r=u,x$ respectively put $c=y,l$ and
$$
 O=N(r)\cap R,\quad Z=O\cap N(c),\quad F=T\cap N(c).
$$
Use the original link $L$ at $r$ on $D$. Its edges run between $O$ and $T$ by the ten row and clique exclusion. The extra contact $p$ at $u$ is isolated. The two nines give independent marked contact sets on $D$ for each paid root. Thus $H$ misses $y,l$ and $F\subseteq Q$. The only possible crossing tips in $D$ on root edges are for $ux,uy,xl,vw$. In particular a chord can have only tip $a$ by reciprocal membership and the exact intersections. These restrictions precede all tests below.

By [Guard §2](../../JointRepair/Guard.md) a simple path from $Z$ to $F$ of length 3, 5 or 7 with every even edge supported in $G[D]$ is necessary on both arms. Shorten at the first tip seeing $c$. No earlier tip need be outside $J$. Four shared tips are impossible. For three the **same** singleton $q$ must see **both** $y,l$, hence precisely $x,u,y,l$ among the roots. Seeing $v$ or $w$ would violate a paid row. The chords $xv,uw,yl$ are all absent in this case by the tips $p$ (for $uw$), $q$ (for $yl$) and any shared tip (for $xv,uw$). For two and one, mark each point of $Q$ by the subset of $\{y,l\}$ it sees. The union must be full, with either a double or two separate providers. All three sizes pass the path test locally as checked below.

## Singleton return on the common exterior

**Theorem (continuation).** Under the domain hypotheses above,
$
 |Q\cap(N(y)\cup N(l))|\ge 2.
$
In particular $|J|=3$ is impossible. For two shared tips, both unshared tips must see a crossing partner. For one shared tip, at most one unshared tip can miss both partners. Guard §2 still requires each partner to occur. The conclusion holds for every admissible row choice.

**Proof.** Write $O_r=N(r)\cap R$ for $r=u,x$. Suppose at most one point of $Q$ sees either partner. Delete that point from $D$ if it exists and call the remaining domain $D^-$. At three shared tips this deletes exactly the unique $q$ forced by the paths. Keep the induced graph $G[D^-]$ and add three sites with these rows.

| Site | Neighbours in $D^-$ | Root restored |
|---|---|---|
| $h$ | $H$ | $w$ |
| $b_u$ | $O_u\cup\{p\}$ | $u$ |
| $b_x$ | $O_x$ | $x$ |

Put just the edge $b_u b_x$ among the sites. The row $H$ is independent by clique exclusion, and both old rows are independent by the ten. Bareness of $up$ makes $p$ anticomplete to $O_u$. The arm rows are disjoint since $R$ contains no tip of $ux$ and $p\notin R$. Their possible intersections with $H$ are harmless since $h$ is isolated among the sites. Thus **no triangle uses a site**, including on the joining edge. The output is $K_4$-free, every site edge is bare and the old marks are exactly those with witnesses in $D^-$. In particular a mark supported only by the deleted point is lost.

Take any output-safe set with old part $E$ and site part $I$. Its old part is safe in $G$ since intrinsic safety on $D^-$ implies ambient safety. Restore $y,l,v$ and the root for each selected site.

* The paid roots work by their two ambient rows. If $w$ is restored, $E$ misses $H$, so the only possible crossing between those rows is harmless.
* At most one arm site is selected because their joining edge is bare. For the restored arm $r$, all selected neighbours of $r$ in $E$ lie in $T$. Indeed its site excludes the old contacts and, at $u$, also $p$. At $x$ the point $p$ is a nonneighbour. The remaining contacts are independent and each spoke is marked in the host via the other end of $ux$. In particular an arbitrarily well supported edge from a shared tip to an old contact cannot block this return.
* A crossing at $r$ with a paid root could only be $rc$ by the chord and row restrictions. Its tips in $R$ were excluded by the arm row, $p$ is harmless, $J$ misses both partners, and no remaining point of $Q$ sees either. The edge $ux$ is never required. The roots themselves are safe.

This restores exactly $3+|I|$ distinct roots on the same $E$ in all six cases. The output has cap at most $C-3$ and order
$
 |D^-|+3\ \ge\ (n-15)-1+3=n-13=M(C-3)+1,
$
contradicting smaller-cap comparison. This uses no secondary minimum and no hypothesis about the two support graphs. If no point was deleted one can even drop a surplus site. The net two-vertex gain in the singleton case uses a replacement of $q$, so it does not assert an induced extension of the entire $G[D]$. $\square$

### Why simultaneous survival does not suffice

The earlier pruning obstructions really can coexist on one local host. [singleton.py](singleton.py) starts from the three-shared example below. Let $t=q_0$ and use the two old contacts $s_u,s_x$ from GuardFamily. For each edge $ts_r$ and each orientation $(d,e)$ of it put a pentagon $e,16,f,g,h,e$ in the link of $d$, using three fresh vertices per orientation. Join $d$ to those fresh vertices and add the four missing path edges. The edge $e$ to 16 already exists. No other contacts are added.

The old crossing sets still meet $N(t)$, so $t$ is excluded from every eligible $S$. The sole protected edge on each arm is $ts_r$ for every cut. Its component at either end contains a pentagon, so no first pruning move is possible. The two obstructions share $t$ and witness 16. The transfer above nevertheless succeeds. This is a local example with no claim of extremality.

From the repository root, Python 3.10+ with assertions enabled gives

~~~text
python -B RamseyRelative/Parallel/118-shared/singleton.py
prices 10 9 9, J 3, both arms blocked on all 8 cuts
net gain 2, all site edges bare, all 6 site sets restore
~~~

The script checks the prices and clique exclusion, enumerates the eligible subsets of the four tips on each arm, builds the output and recomputes marks. For each safe site set it checks the restored roots alone and with every compatible old singleton and pair. This suffices on the example since any new forbidden edge or triangle contains a restored root and at most two old points. The universal theorem is a paper proof independent of this check.

## A cut with two independent new rows

On one arm choose **any** $S\subseteq T$ with
$$
 F\subseteq S,\qquad S\cap N_L(Z)=\varnothing .
$$
Such choices include $F$ since tips of $rc$ are independent. Put $U=T\setminus S$, $W=O\cap N_L(S)$. Protect the original edges
$$
 P=E_L(U,W).
$$
Here protect means never erase the edge itself. Its witnesses may disappear. The second row is
$$
 I=S\cup(O\setminus W)\cup(\{p\}\text{ if }r=u).
$$
This is independent and includes every bare contact and crossing tip needed at $r$. The original link edges avoiding it are precisely $P$.

Start at $D'=G[D]$. At either endpoint $d$ of a protected edge inspect the **current** graph on $N_{D'}(d)$. In a nontrivial bipartite component where all protected neighbours in that component are on one shore and at least one is present, erase the spokes from $d$ to the other shore. Recompute marks. Repeat in any order until no move remains.

Each erased edge was marked. Every triangle lost has a retained spoke now bare since all its witnesses were on the erased shore. No new triangle appears. Hence every intrinsically safe set after one move was safe before it, including with respect to old bare edges. This composes even when centres change. No protected edge disappears. Termination follows by edge count.

**Return lemma.** If no protected edge is still marked, add two nonadjacent vertices to the final $D'$ with rows $H,I$. Both rows remain independent. All new edges are bare and there is no new triangle or four-clique. The exterior part of any safe selection projects back to an intrinsically safe set in $G[D]$, hence an ambient-safe set. Restore $y,l,v$ always and $w$ when the first vertex was used, since then $H$ is missed. Restore $r$ when the second was used. Missing $I$ covers its bare and crossing conflicts. Any remaining original one-root triangle needs both ends of a protected edge, now bare. This proves cap at most $C-3$. But the order is $n-13=M(C-3)+1$, impossible. No mark minimum at the smaller cap is used.

Even before deletion this family of cuts detects ordinary path failure. Start with $S=F$ and repeatedly include any tip joined by an originally supported link edge to $W$, updating $W$. Reaching a neighbour of $Z$ gives the alternating walk of Guard §2 read backwards, reducible to a simple path. Otherwise the stable cut has no supported protected edge. Conversely a path must cross each cut on a supported step, by following it backwards from $F$ until leaving $S$ on the tip side.

## What must survive

Let $P^*$ be the protected edges marked at termination. It is nonempty by the lemma. For each $dz\in P^*$ the component of $z$ in the current link of $d$ is nontrivial. Either it contains an odd cycle or the opposite shore contains another protected neighbour $z'$ of $d$. Then $dz'\in P^*$ and an odd simple path joins $z,z'$ in that link. It has length at least three since the opposite endpoints are on one independent side of $L$. This holds also with $d,z$ reversed, in the same edited graph. Thus if all those links are bipartite the graph of $P^*$ has minimum degree at least two on its incident vertices and contains an even cycle. Original bipartiteness suffices. Every surviving witness and path also exists in the original $D$. A witness of $tz$ for $t\in U,z\in W$ misses $r$ by clique exclusion and lies outside $T$ by independence.

In particular take $S=F$ on each arm. Every $z\in W$ misses $c$ by independence of the tips of $rc$. For $t\in J$ a neighbour $z$ lies outside $H$ and a witness also lies outside $H$. The following alternatives apply separately on both arms.

* **Three shared (pruning alone, superseded by the singleton return).** $U=J$ and $W$ consists of old contacts seeing the unique $q$. A surviving $tz$ has $t$ shared and $z$ seeing $q$. In the absence of odd cycles in the relevant links, at least two shared tips and two such old contacts participate in a cycle of length four or six. At each such old contact the odd path in its link must connect two shared tips, even though $q$ is also in that link.
* **Two shared.** If both points see $c$, the bipartite-link case forces a supported rectangle on the two shared tips and two old contacts seeing at least one provider each. If just one sees $c$, the other can join $J$ on the excluded side. A cycle then still uses a shared tip. In the split case these tests use different providers on the two arms.
* **One shared.** With three providers on an arm, $U=J$ is a singleton. Some surviving old endpoint must have a nonbipartite link component containing that shared tip. With two providers a cycle forces a rectangle using the shared tip and the nonprovider. With one provider a cycle may use only the other two unshared tips. The cycle conclusions here require bipartite links as above.

For any size, putting additional eligible nonproviders into $S$ tests whether the obstruction can persist without them on the excluded side. No simultaneous choice of surviving edges across cuts is asserted.

## Ordinary guards and the exceptional quartet

In the original $G[D]$ put $D_r=O\setminus H_0$ on each arm. Use
$$
 A_r=Z\cup\{z\in D_r:\exists j\in J,\ jz\in E(G),\
 N(j)\cap N(z)\cap D\ne\varnothing\},\qquad A=A_u,\ B=A_x .
$$
These are independent and disjoint since the old contacts are independent and no old point sees both roots. They include every required old endpoint, even for a witness outside $R$. No $J$ edge to $H_0$ is possible. Thus the ordinary first assignment of [Guard §1](../../JointRepair/Guard.md) works. At $u$ it excludes $H,Q,A$, at $x$ it excludes $B,Q$. The [Bare §5](../../JointRepair/Bare.md) common-neighbour test remains available on its stated graph. No use is made of Bare §§3–4.

For the exceptional four lists missing $K$ in Guard §1, $Q$ is excluded but $B$ need not be. A selected supported $jb$ with $j\in J,b\in B$ adjacent to $j$ gives the triangle $xjb$ in the host. The pair alone is intrinsically safe, so if both miss $K$ it defeats common-guard coverage for $a,x,y,w$ even though ordinary coverage passed.

Here is a supplementary quartet test. Use the standard three-set hub cover of Guard §1 covering all $N(a)\cap D$, with its independence and anticompleteness conditions for these enlarged $A,B$. In $G[D]$ protect **all** supported $J$ to $B$ edges and run the deletion rule only at centres in $J$. If none of these edges remains marked, the quartet works. Indeed original unsupported pairs cannot be selected by projection, and protected pairs now have bare edges. At $x$ this covers all extra conflicts off $Q$. The hub has no selected contact when $K$ is missed and the other roots work by the paid rows. The ordinary restorations still hold by projection. Install the same fifteen sites and rows on the edited exterior. Independence and disjointness requirements persist, no site triangle appears, and every output mark was an old mark inside $D$. The loss of $yv$ is strict at order $n$, contradicting minimality. Thus given such a cover, some shared tip must have a link component containing a protected neighbour and either an odd cycle or an odd path between two protected neighbours. This conclusion concerns the quartet test's own edit sequence.

## Replay and strictness

From the repository root with Python 3.10+ and assertions enabled run

~~~text
python -B RamseyRelative/Parallel/118-shared/shared.py
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
J 3 prices 10 9 9, both paths, hub conflict, both cuts repaired
J 2 prices 10 9 9, both paths, hub conflict, both cuts repaired
J 1 prices 10 9 9, both paths, hub conflict, both cuts repaired
~~~

[shared.py](shared.py) first calls [guard.py](../../JointRepair/guard.py) on the unmodified [GuardFamily §4](../../JointRepair/GuardFamily.md) control. Its shared witness is distinct from the notion of shared tips here. For the other lines move $q_0$ and respectively two, one or zero of the two tips other than $q_0,q_1$ into $J$ by removing contacts to $y,l,H_0$ and adding $v,w$. The script checks clique exclusion, prices by the original cover checker, both paths (through $q_0,s_r,q_1$ with middle witness 16), and an actual supported pair outside the standard hub guard. Here $A,B$ include $s_u,s_x$ since both see $q_0$ with witness 16. The hub contacts are unchanged, with the same placement as the control. At $q_0$ the link on $D$ is a star with centre 16 plus isolates. Erasing the centre spoke makes the residual edges bare for $S=F$ on both arms. The script checks this explicit move and also runs deterministic repeated deletion. These are local separations only. No extremality or cap is assumed for the modified hosts.

**First remaining obstruction.** With two shared tips, both remaining tips must see at least one partner. Removing both and installing the three sites gives only $n-14$, compatible with smaller-cap comparison. A nonempty supported remainder can resist both endpoint deletions. The argument does not force a hub cover or a different fourth label in that situation. Existence of a first failure realizing the remaining patterns is unresolved. All new implications are paper proofs. The computations check examples only, with no conjectural step or new Lean compilation.

Source and refreshed head of research/rr-joint-repair at setup were both 6c673c32fa0c636a110600bbd9a2e112e86d5bea. The continuation starts from 9ab91b5184b5ac990b3955596835a70e655908e1 on the same assignment branch. The source was unchanged at the continuation check.
