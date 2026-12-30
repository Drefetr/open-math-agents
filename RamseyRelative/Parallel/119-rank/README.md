# 119 · Three guards and the cost of replacing a trace

Paper results at [the pin](https://github.com/Drefetr/open-math-agents/commit/6c673c32fa0c636a110600bbd9a2e112e86d5bea). No new Lean claims or conjectural computation.

[Tight equality with both supported paths](Tight.md) gives a further repair test and forces at least two units of ambient rank loss on restricted subsets.

[Conversion to the original ranks](Conversion.md) gives conditional strict-loss and repair criteria, including a simultaneous test using pairs of exclusions. The unconditional step is open.

[Local obstruction with both paths](Obstruction.md) gives a family where the original rank sum is tight and every Conversion cross pair is illegal. The first-failure order and global minimality remain essential distinctions.

[Excluding the common witnesses](Payment.md) repairs that family by changing the bare spokes before completion. First-failure order also rules out any cover of the surviving tight remainder by four neighbourhoods.

[Splitting the witnesses](Split.md) extends Payment to nonuniversal contacts. A surviving witness must occur in two tight selections for opposite endpoints. The supplement gives rank tests and a family where all eight splits repair.

[The triangle component argument](Arms.md) forces an obstruction on each arm by smaller-cap order. It gives a further exclusion when the two Split selections cannot jointly survive all sign choices and simultaneous bare additions. The general exclusion remains open.

## Setting and result

Assume the minimum-marked first failure at $n=M(C)+1$, $S(G)\le C$, and the exceptional mixed five-tip hypotheses of [Bare §§1–2](../../JointRepair/Bare.md), including all its root return and crossing conditions. Marks mean triangle edges. Safety forbids bare edges and triangles. Write $\rho$ for safety rank using **original ambient** marks. Intrinsic safety uses the indicated graph's own triangles and marks. Use the cycle $x,u,y,v,w,l$ and the price rows $10,9,9$ at $ux,yv,wl$. The last two leave $D$ of order $n-15$. Write

$$
T=D\cap T_{ux},\quad H=D\cap T_{vw},\quad J=T\cap H,\quad Q=T-J,\quad
R=D-(T\cup\{p\}),\quad H_0=R\cap H.
$$

Here $|T|=4$, $p\in H-T$, $up$ is bare. Use any fixed allowed $A,B$ of Bare §2, with support in $G[D]$. These are subsets of the old $u,x$ contacts in $R-H_0$ chosen to include respectively all $uy,xl$ tips there and all contacts making a supported edge to $J$. As in [Guard §3](../../JointRepair/Guard.md), set

$$
U=B\cup H_0\cup J,\quad W=R-(A\cup B\cup H_0),\quad
X=W\cap N(U),\quad W_0=W-X,\quad q=C-4,\quad g=\rho(U),\quad r=\rho(W_0).
$$

A candidate in $U$ meets both $B$ and $H-\{p\}$ and each selected $b$ has a common neighbour in $D$ with **each** selected opposite tip and with $p$. Use $G[D]$ for all these tests. Let $g_*$ be the largest candidate size. Candidates are ambient-safe by independence of the shores and support of every present cross edge. Put $d=q-r-g_*$.

A guard on $W$ consists of disjoint independent $S_6,S_0,S_{12}$ with $S_6$ anticomplete to $A$ and $S_{12}$ anticomplete to $Q$. Write $S$ for their union, and $\beta(X)$ for maximum coverage with $S\subseteq X$.

**Theorem.** In a surviving failure
$$
|X|\ge\beta(X)+d,\qquad d\ge g-g_*\ge0.
$$
For every maximizing assignment, put $Y=X-S$, $e=|Y|-d$. For every ambient maximum $P$ on $U$,
$$
|Y\cap N(P)|\ge g-g_*.
$$
The same trace pays these charges simultaneously for all $P$. At equality $e=0$ the entire residual is intrinsically safe in $D$ together with $p$, a top of $W_0$ and a maximum candidate. If also $d=g-g_*$, **each** residual vertex meets every $P$. At one unit of slack the exact alternatives and stronger repair tests are below. Failure of a necessary trace test certifies a same-order repair with fewer marks. The path and order tests separately use smaller-cap induction.

## 1. Joint trace and edits

Optionally form $F$ from $G[D]$ by the following thinning, including the option of no edit. At one vertex $z$ consider the link induced on its neighbours in $G[D]$. In any collection of nontrivial bipartite components erase spokes to one shore per component. Only marked edges disappear. Every lost triangle contains a retained spoke now bare, as all its tips were on the erased shore. Thus intrinsic safety projects back. This is the argument of Bare §5 at an arbitrary centre.

Compute candidates again using only common neighbours in $F$, calling their maximum $g_F\le g_*$. Complete all missing $H,B$ pairs with no common neighbour in **that same $F$**, obtaining $F^+$. One new edge in a triangle is impossible by the witness test, two by independence of the shores, three by bipartiteness. The added edges are bare. Edges already present without support are bare too. Thus safety projects to $F$ and then to $G[D]$.

Use the fifteen-site graph of Bare §2 with group masks $192,52,3840,28672$ for $A,B,H,Q$. Add $S_6$ at 6, $S_0$ at 0 and 3, $S_{12}$ at 12 and 14. Completion changes no pair within a final row. Indeed $W$ misses all four classes as sets, 0 and 3 start empty, 6 starts with $A$, and 12 and 14 start with $Q$. The two anticompleteness tests give independence. Each repeated pair of sites is nonadjacent and each original group independent, so adjacent sites have disjoint rows. Hence there is no triangle through a site. After recomputing marks the only marks are those of $F$, a strict decrease from $G$ since at least $yv$ is gone. Clique exclusion follows as well.

For **each** edit and guard there must therefore be an intrinsically safe $E$ in $F^+$ and a compatible independent site list of length $k$ with $|E|+k>C$. For clarity, apply the unaugmented Bare §2 table, which bounds $k$ from above. Missing $H$ pays four roots, plus the corresponding extra roots for missed $A,B$ if $Q$ is also missed. Hitting both $H,Q$ pays three. Hitting $H$ alone among these two pays $y,l,v$ and at most four sites occur. A fourth is paid by $x$ if $B$ is missed or by $u$ if $A$ is missed and $p$ absent. These returns apply because $E$ projects to intrinsic safety in the original $D$, so any selected link edge to $J$ is supported there. Hitting both $A,B$ allows only three sites. Consequently $k=4$, $|E|=C-3$, $p\in E$, $B$ hit, $A,Q$ missed. If $p$ alone hits $H$, deleting it permits the four paid roots and $u$, impossible.

The four possible lists outside the $B,H$ groups are
$$
036(12),\quad 067(14),\quad 06(12)(14),\quad 136(12)
$$
with parentheses denoting two-digit indices (Guard §1 and the replay below). All use 6, meet $\{0,3\}$ and meet $\{12,14\}$. Thus **all** of $S$ is missed. We have proved
$$
E=\{p\}\ \dot\cup\ L\ \dot\cup\ Z\ \dot\cup\ K,\qquad
L\subseteq W_0-S,\quad Z\subseteq X-S,\quad K\text{ a candidate in }F,\quad
|L|+|Z|+|K|=q.
$$
Indeed completion forces the candidate tests, including for original edges. In particular candidates exist. Conversely such a safe trace in $F^+$ takes the first displayed list and violates the cap. This makes trace absence an exact repair test for this construction.

## 2. Charging the loss

For any ambient-safe $P\subseteq U$ put $V_P=W-N(P)$ and $s_P=\rho(V_P)$. The parts $P,V_P$ are anticomplete. Any ambient-safe selection in $V_P$ combines with $P$ and $u,y,l,v$. At $u$ the contacts on $P$ lie among the independent $vw$ tips, those on $W$ are independent by the old row, their spokes are marked and $A$ covers $uy$. The other returns use Bare §1. Hence
$$
r\le s_P\le q-|P|.
$$
Taking a maximum $P$ proves $d\ge g-g_*$. In the trace, $L\cup(Z-N(P))$ lies in $V_P$ and is ambient-safe. Therefore **for every** such $P$,
$$
|Z\cap N(P)|\ge q-s_P-|K|\ge |P|-|K|.
$$
This replaces the selected candidate without assuming that $P$ passes its witness tests.

Fix a maximizing guard on $X$. Allow any extension of its three classes into $W_0$, calling the extra union $I$. The exact accounting is
$$
e=|Y-Z|+(r-|L|)+(g_*-|K|).
$$
All terms are nonnegative, proving the bound. More generally with any guard on $W$ the same identity uses $Y=X-S$ and $e=|Y|-d$. In particular
$$
e\ge r-\rho(W_0-I)+g_*-g_F
$$
for the extensions. One may further add $|Y|-\rho(Y)$ on the right. All charges refer to a single choice of edit and guard.

## 3. Equality, one unit, and mandatory witnesses

For a fixed assignment and edit:

* At zero all of $Y$ is forced, $L$ is a top, and $K$ has size $g_*$. In particular any drop in $g_F$ or any compatible extension lowering $r$ repairs. Even a single vertex common to all tops of $W_0$ must have a neighbour in $S_0$ and in each of $A\cup S_6,Q\cup S_{12}$, or it can be guarded. This holds for every maximizing assignment. If $d=g-g_*$, the contact bound gives $Y\subseteq N(P)$ for every maximum $P$. Equivalently $\rho(U-N(y))<g$ for each $y\in Y$.
* At one the possibilities are exactly one omitted residual point with both maxima, all of $Y$ with a one-unit loss on $W_0$, or all of $Y$ with a one-unit candidate loss. These are alternatives subject to joint safety. In the last case every maximum $P$ owes at least $g-g_*+1$ contacts. A forced rank loss on either side forces the entire residual. If $\{p\}\cup Y$ contains a forbidden pair or triple in $F^+$, only the omission case survives. A single point of $Y$ must hit **all** such obstructions. Empty intersection repairs, and singleton intersection fixes the omission. At $d=g-g_*$ any omission must also belong to every nonempty $Y-N(P)$ for maximum $P$, since all retained points then meet every maximum.
* In general one can decide forced membership exactly at one by listing each $y\in Y$ for which $Y-\{y\}$ extends with $p$ and both maxima to safety in $F^+$. The complement of this list in $Y$ is mandatory. If the list is empty, test the two full-residual cases. These are finite subset tests, with no claim of efficient search.

Here are two concrete common witness tests. For a fixed $F$, intersect the candidates of size at least $g_*-e$ (or impose the sharper minimum from the accounting). Every point in this intersection is mandatory across all maximizing guards for that edit. One can equivalently test whether forbidding the point lowers the candidate maximum below the threshold, counting an empty family as impossible. The analogous test applies to tops of $W_0$ with threshold $r-e$. At zero the common mandatory residual points across assignments are exactly $X$ minus the union of all maximizing guard unions. At one take the intersection of the individual mandatory residual sets above. No common trace is assumed.

If $b$ and $h$ are compulsory opposite points, allowing $h=p$, they need a witness in $F$. To test for a **single witness valid across choices** for a fixed $b$, intersect $N_F(b)\cap N_F(h)$ over $p$ and all tips $h$ occurring with $b$ in feasible traces under consideration. Nonemptiness is exactly the common-witness condition. Pairwise support alone does not imply it. There is a useful stronger exclusion even without computing feasible traces. Suppose $b,h$ are forced by the original candidate threshold, hence remain forced under thinning since candidates only disappear. In the original link at $b$, the set $N_D(b)\cap N_D(h)$ (neighbourhoods restricted to $D$) must contain an isolated point, meet a nonbipartite component, or occupy both shores of some bipartite component. Otherwise erase a shore per component covering the entire set. No witness survives. In particular a **unique** witness must be isolated or in a nonbipartite component there, and likewise at $h$. The same erasure works on the union of witness sets for a family of pairs sharing a centre if every eligible candidate needs at least one of the pairs.

There is also a test for forced **selected** points anywhere in the trace. Two such points forced independently of the edit cannot be adjacent with one lying in a bipartite link component at the other in $G[D]$. An isolated contact is already bare, otherwise retain its shore and erase the opposite one. Completion creates no triangle. Thus if all links at points of a mandatory set are bipartite, that set is independent and anticomplete to the remaining mandatory points. For example at equality this applies to $Y$ against the common tops and compulsory candidates, separately for each guard. At one, every such incompatible pair inside $Y$ forces an omission for its own edit only.

## 4. Both supported paths on the same exterior

For this section assume $\Delta_3(C)\ge13$ and smaller-cap comparison. By [Guard §2](../../JointRepair/Guard.md) both arms need the odd paths described there. Two ways to couple them to the preceding tests follow.

First take $P_u=W\cap N(u)$ and $P_x=W\cap N(x)$. They are disjoint independent sets and $P_u$ misses $N(A)$ by the old row. Use them simultaneously at 6 and at 0, with **any** independent $I'$ in the remainder of $W$ anticomplete to $Q$ at 12. This deletes every old internal path vertex in $W$ on both arms, for every choice of paths. For $S=P_u\cup P_x\cup I'$ the necessary inequality is
$$
|X-S|\ge d+(r-\rho(W_0-S))+(g_*-g_F).
$$
In particular if these guards maximize on $X$ at equality, the entire old contact deletion in $W_0$ must preserve a top. Even without maximality this charges contacts outside $X$ against the available slack. Internal vertices in $H_0,A,B$ are not charged by this argument.

Second choose the thinning centre $z$ outside **both** $D\cap N(u)$ and $D\cap N(x)$. For the very same $F$ used to price $g_F$, both paths must still exist **before completion**, with even edges supported in $F$. In detail the root links are unchanged. For either root $t=u,x$ with partner $c=y,l$ start with the $tc$ tips in $D$ and the bare contacts of $t$ there. Close under a link step followed by an $F$-supported link step. If the closure is independent, add to $F$ two nonadjacent sites, one seeing $H$, the other seeing the root link minus the open link neighbourhood of the closure. The latter row is in an old neighbourhood, so no four-clique arises. Promoted edges were marked via $t$ in $G$. Crucially no retained bare spoke at $z$ is promoted, since $z$ is outside that row and $H$ is independent. Thus a safe selection restricts to ambient safety even for triangles lost in thinning.

Return $y,l,v$, also $w$ for the first site and $t$ for the second. The closure has bare spokes at the second site. A selected conflicting link pair cannot be wholly in its row. With an omitted endpoint it needs support in $F$, forcing the other endpoint into the closure. This proves the returns as in Guard §2. But $|D|+2=M(C)-12>M(C-3)$, impossible. Hence a closure edge exists on each arm. Concatenate its two reaching walks with the edge between them, reversing the second walk. Bipartiteness allows deletion of even loops preserving support parity. The resulting simple odd path runs from an old crossing tip to $Q\cap N(c)$, has length 3, 5 or 7 by independence of the starts and $|T|=4$, and has every even edge supported in $F$.

In particular erase one shore of **every** nontrivial bipartite component at such a $z$. No pair in those components keeps $z$ as a witness. Each arm must have a path avoiding all even steps supported solely by $z$ there, while the candidate loss is bounded by the same slack budget. If the loss consumes one unit at $e=1$, both paths must coexist with a forced full residual for that edit. This test does not require that the two paths or the selection survive unchanged.

## 5. Order and the first obstruction

Use $M(0)=0$, $M(i)=R(3,i+1)-1$ otherwise and $\Delta_j(C)=M(C)-M(C-j)$. The partition gives
$$
n=16+|A|+|Q|+|U|+|W|.
$$
For each ambient-safe $P\subseteq U$, $W$ splits into $V_P$ and $X\cap N(P)$. Intrinsic safety on $V_P$ implies ambient safety, so smaller-cap comparison at the **actual** $s_P\le q-|P|$ gives
$$
|X\cap N(P)|\ge
\Delta_{C-s_P}(C)-15-|A|-|Q|-|U|.
$$
For every maximizing guard and maximum $P$ combine this with the residual charge to get
$$
\beta(X)+d+e\ \ge\ |X\cap N(P)|\ \ge\
\max\{\Delta_{C-s_P}(C)-15-|A|-|Q|-|U|,\quad
|S\cap N(P)|+g-g_*\}.
$$
At $d=g-g_*$ we have $s_P=r$ for every maximum. Then the entire Guard §3 order floor must be paid by contacts of **each** maximum individually. In general the original floor for $|X|$ still follows by bounding $W_0$ at $r$. One may also bound $|U|$ by $M(g)$ since $g\le q$. The anticomplete decomposition here uses actual ranks only. The unsignability or marked-component premises of [111-synthesis §§3–4](../111-synthesis/Bridge.md) are unavailable for arbitrary shores.

The first unresolved tight case already allows $d=e=0$ with $X$ fully guarded, both paths surviving, and a compatible top and maximum candidate for every edit and guard. A general repair would have to break that compatibility or use other information. No realization as a first failure is claimed. The argument does not settle unrestricted comparison.

## 6. Deterministic control

From this directory at the pinned dependencies run `python -B control.py` (Python 3.13.4, standard library). Output:

~~~text
Forced selections [[0, 3, 6, 12], [0, 6, 7, 14], [0, 6, 12, 14], [1, 3, 6, 12]]
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
X = beta 13 W0 23 g = g_star 25 output 51 marks 311
~~~

This imports [guard.py](../../JointRepair/guard.py) and replays [GuardFamily §4](../../JointRepair/GuardFamily.md) at $t=21$. Its list check enumerates all four-subsets of the allowed sites. For the cap checks it groups equal open neighbourhoods (independent twins, all selectable if one is selected by replacing any offending twin in a forbidden pair or triangle). The weighted deletion recurrence branches on deleting a class or keeping it, forcing out its partners in forbidden pairs and shortening incident triples. Both branches reduce the active domain and exhaust the possibilities. The code checks the surviving selection directly.

For the minimal $A,B$, all of $U$ passes the candidate tests. In the notation of the control, guard the $B$ block's $c$ part with $s_u$ and label 17 at 6, label 16 at 0 and 3, and the $B$ block's $d$ part at 12 and 14. These cover exactly $X$, proving optimality by cardinality. The remainder $W_0$ is the hub and $A$ blocks and the last part of the $B$ block. The first two are complete tripartite with equal part sizes 1 and 5 respectively, the last independent of size 5, with no edges between these pieces. Thus $r=2+10+5=17$ (take two parts in each block), $q=47$, $d=5$. The trace bound fails by five, certifying the new repair independently of the exact output solve. This local example has both paths and is already repaired by the known hub method. It is no first failure.
