# Bounding the deficit before thinning the root lists

The large gap in [WitnessLifts](WitnessLifts.md) can be cut off **before** choosing the witnesses. Install one triangle-free graph on the opened labels. At any independent opening this gives a joint contact obstruction at inverse Ramsey depth. When adjacent labels have disjoint original neighbourhoods it also gives, inside **every terminal list**, sublists forced by genuine maxima for every root at once. There is no claim that these smaller sublists jointly pay all the original deficits.

## 1. Shallow lists at every independent opening

Let $G$ be four-clique-free of safe rank $C$, with safety excluding triangles and bare edges. At its order and cap suppose $G$ minimizes marks (edges in triangles). Take independent roots $I$ of size $m$ including a marked vertex, exterior $W=V(G)-I$, and **any** triangle-free template $F$ on $I$, of independence number $a$. No disjointness is required here.

For root $i$ its full blockers on $W$ are original bare neighbours as singletons and edges tipped by $i$ as pairs. For sublists $P_i$ of these blockers let $R_P(S)$ be the roots with no entry contained in $S$. Use initially every intrinsically safe $S$ of $G[W]$. Require
$$
              \alpha(F[R_P(S)])\le C-|S|.                         \tag{1}
$$
Full lists work since all full answers can be returned simultaneously. Only $|S|\ge C-a+1$ needs testing. Thin to any inclusion-minimal system, allowing removal of singletons too.

Use Boolean variables $c_{iv}$ for installing a contact to an original neighbour $v\in W$. Impose

* for each listed singleton its contact, and for each listed pair the disjunction of its contacts,
* for each root, negative pairs on adjacent points of its link,
* for $ij\in E(F)$, negative pairs on $c_{iv},c_{jv}$ at every common neighbour $v$.

**This 2-SAT system must be inconsistent.** Otherwise use $G[W]$, the template and exactly the indicated contacts. No triangle meets a root. All new contacts and template edges are bare, and no exterior edge gains support. A safe selection on exterior $S$ can use only an independent subset of $R_P(S)$. By (1) the output has cap at most $C$ at unchanged order, with a strict mark decrease.

Every positive clause at $i$ has a private $S$ and an $F$-independent $K$ of size $d+1$, where $d=C-|S|\le a-1$. Removing the entry permits such a $K$ by (1). It must contain $i$, with the removed entry its sole blocker on the list there, and all of $K-i$ already answering. With witnesses frozen in $G$,
$$
           0\le C-s_G(S\cup K)\le d\le a-1.                       \tag{2}
$$
In fact if $u$ of $K-i$ are blocked by discarded entries, the bound is $u$ by returning the others. Equivalently the gap plus one is the minimum matching size over all projections of full blockers in $S$ at roots in $K$ to one point each. This follows from the vertex-cover argument of [WitnessLifts §2](WitnessLifts.md#2-simultaneous-lifting-and-the-exact-shortfall), since $|S|+|K|=C+1$.

Take $a$ least with $M(a)\ge m$, where $M$ is the triangle-free Ramsey order at bounded independence. An induced $m$-vertex subgraph of an extremizer supplies the template. Thus for **every** opening as above a contradiction must already be certified by clauses with deficits at most $a-1=O(\sqrt{m\log(m+1)})$ by [Ramsey growth](RankLoss.md). A contradiction may involve shared contacts, even just competing bare singletons. The formula is for the chosen lists. Its inconsistency alone is not a test of every cap-preserving wiring.

If adjacent labels have disjoint **bare** neighbourhoods, the singleton clauses alone are satisfiable by installing their indicated contacts. Thus every contradiction must involve a pair, even if the full neighbourhoods overlap.

The choice of lists matters in general. Take a complete bipartite graph with two roots and three common neighbours. Attach a triangle at the first root with two new points $u,v$, and a private leaf at $u$. The exterior rank and original rank both equal five. In the exterior the last three points contribute at most two and selecting a root in the original excludes all common neighbours. Join the roots in the template. Every full exterior maximum uses all common neighbours. A single listed common neighbour at each label suffices for (1), since any smaller selection has room for one template vertex. Both singletons are necessary for these lists. Choosing the same neighbour gives an inconsistent formula, while choosing different neighbours gives a repair. An arbitrary failed thinning below first-failure order therefore cannot certify that all wirings fail.

## 2. When the template fits the original rows

Now suppose $N_G(i)\cap N_G(j)=\varnothing$ whenever $ij\in E(F)$. Use (1) throughout [LiveForcing](LiveForcing.md) in place of the answer count. In detail, start with exterior support $D_0$ from triangles in $W$. At each step minimally extend the lists for all triangle-free $S\subseteq W$ with $E(G[S])\subseteq D_t$. Use [ForcedRows §2](ForcedRows.md#2-the-local-problem-at-a-tentative-active-set-d) on the listed pairs separately in each link. Retain listed singletons bare. They are isolated in the original link. Update $D$ by adjoining all link edges among the forced vertices of each root.

This has the same monotone termination proof. No template edge can create a triangle in any of these subrows. At stability the supported exterior is exactly the one tested, and every safe selection uses only independent answering roots. Consequently every originally marked spoke must be forced at termination. All original exterior supports are then restored. Already the first minimal lists force some component, or the process would have stopped without any marked spokes. Each new necessary entry has (2) at its round. At later rounds its private selection must contain a newly supported edge, since the earlier lists already suffice on earlier selections.

There is a second conclusion, independent of the path to stability. Let $P$ be **any** lists satisfying (1) on every originally safe exterior selection, in particular the terminal lists. For each root $i$ consider the following bank of original maxima $T$:

1. $T$ is intrinsically safe in $G-i$ and has size $C$.
2. $(T\cap I)\cup\{i\}$ is independent in $F$.
3. $T$ avoids every originally bare neighbour of $i$.

Write $S=T-I$. At every such $T$, the list $P_i$ must contain a pair in $S$. Indeed $T\cap I$ are full answers on $S$, and if $i$ also answered they would violate (1). Thin the pairs of $P_i$ to any minimal cover $Q_i$ of this bank, separately for each $i$.

**Genuine maximum witnesses.** Every marked spoke at $i$ is forced by $Q_i$ alone. Every entry has a private original maximum with at most $a-1$ other roots. In particular all entries have zero gap on their own private banks.

To prove forcing, keep $G-i$ intact, add the template, and change only the old row of $i$ using the local construction on $Q_i$, keeping all originally bare spokes. No template edge creates support. If there is an excess it uses $i$. Removing $i$ leaves an intrinsic safe $C$-set of $G-i$: an edge which would become bare there cannot have been selected with its sole remaining tip $i$. Template edges stay bare. The other two bank conditions hold by construction, so a listed pair blocks the excess by a bare spoke or a retained triangle. Thus any unforced marked spoke gives strict descent. Minimality supplies each private maximum. The banks and sublists can all be recorded together because each proof uses the same $G,F,P$. We did not install independent single-root optimizers simultaneously.

## 3. Physical competition in that same maximum

For a private pair $xy\in Q_i$ maximize $|T\cap I|$ over its private bank. Put $D=T\cap I$, $S=T-I$. Take any $F$-independent group $U\subseteq I-(D\cup\{i\})$ avoiding template neighbours of $i$. Write $Y=D\cap N_F(U)$. Suppose $Z\subseteq S$ hits all full blockers in $S$ of the roots of $U$. Then
$$
                  |U|\le |Y|+|Z|-\mathbf1_{Z\ne\varnothing}.       \tag{3}
$$
Indeed $(T-(Y\cup Z))\cup U$ is safe in $G-i$. Root contacts cannot have lost a tip upon deleting $i$, by independence of $I$. The new root set remains compatible with $i$ in the template. This proves the weak inequality. At equality with $Z$ nonempty the new maximum uses more roots and still avoids the original bare neighbours of $i$. Its exterior is contained in $S$, so the bank cover must still hit it by the sole pair $xy$. This contradicts maximality.

In particular, with $Y$ empty every projection of the actual blockers of $U$ admits a matching saturating $U$ even after forbidding any one projected point. Every such root has two disjoint blockers by the triangle-free link argument of WitnessLifts. More generally one can include the template neighbours in $D$ as additional matching choices. Apply (3) to every subgroup to get Hall even after banning one exterior point.

## 4. Consequences and boundary

* If the original root neighbourhoods are pairwise disjoint, the inverse Ramsey template works throughout §§2–3. For a single prescribed root one may instead take a template star to its disjoint-neighbourhood partners. Every private maximum of its bank then avoids those partners.
* The arbitrary-gap construction of [WitnessLifts §4](WitnessLifts.md#4-even-the-forced-component-can-have-only-maximum-gap-witnesses) has $m$ independent roots with disjoint neighbourhoods and exterior rank $C-m+1$. Just one template edge gives $a=m-1$, so (1) holds with **all lists empty**. Replacing the roots by that edge and isolates pays at unchanged order and removes their marks. This works without invoking the compulsory bonus points.
* The same argument tolerates a common deletion $Y$ outside the roots and an intended drop $k>0$. Use the surviving exterior and replace $C$ in (1) by $C-k$. Full lists need no longer suffice. If feasible lists and the §1 wiring exist, the output contradicts smaller-cap comparison whenever $n-|Y|>M(C-k)$ at the least failing cap. Only exterior selections of size at least $C-k-a+1$ are tested. The bank conclusion uses unchanged order and is not asserted after deletion.

The outstanding distinction is between early and terminal witnesses. A genuine maximum in §2 can use exterior edges supported only by other roots. Such a maximum need not be available at initialization. For overlapping rows the inverse Ramsey template can also introduce cross-root clauses in §1. Neither issue is settled by the individual banks.

[Checks](template_forcing.py) test the constructions, witness bounds and the physical competition inequality.
