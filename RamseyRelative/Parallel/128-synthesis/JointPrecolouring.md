# Joint precolouring and minimal exchanges

**Result.** For a fixed witness pair the anchored colouring is always impossible, even without minimum markedness. The stronger information is a matching certificate that survives **every** choice of one mixed pair per conflict. Each minimal exchange gives a uniquely two-colourable reduced system. Two different minimal exchanges for the same data require genuine three-variable triangles in specified directions.

This continues [private restoration](PrivateRestoration.md) and [crossing erasures](CrossingErasures.md). The arguments are symbolic. All forbidden sets are original bare edges and triangles unless a change of graph is explicit.

## 1. The joint test and its limitation

Fix a graph $G$ of safe rank $C$, a mark $xy$, a set $S$ of size $C+1$ safe in $G-xy$ (edge erasure), and an original top $T$ missing $x,y$ and every common neighbour. At the global zero-label endpoint minimum markedness supplies $S$ and pair resistance supplies such a $T$ safe even after deleting the two vertices. The proof below needs only ambient safety of $T$.

Write
$$
 H=T\cap S,\qquad U=T-H,\qquad V=S-(H\cup\{x,y\}),\qquad
 |U|=n,\quad |V|=n-1.
$$
Both $H\cup V+x$ and $H\cup V+y$ are tops. In $H\cup U\cup V$ project each forbidden set by removing $H$. Every resulting constraint has size two or three and meets both $U$ and $V$. Give $X=U\cap N(x)$ the first colour and $Y=U\cap N(y)$ the second. These anchors are disjoint. Any neighbours in $H$ can be assigned consistently to the corresponding split of $T$.

A colouring with no monochromatic constraint gives two safe selections by adjoining $H$ to each class. It also gives the proposed restoration assignment, by restricting the colours on $V$ to the common neighbours of the split. Conversely, a successful partition of those common points would colour the remaining private points of $V$ opposite their private selected side, as in the proof of [the two restorations](PrivateRestoration.md#3-a-simultaneous-repair-test-on-the-common-neighbours).

**Direct contradiction.** The two sizes sum to $2C-1$. Hence the larger is a top. If it is the first class with $H$, it can take $y$ back. Any new conflict would have to meet $U$ since $H\cup V+y$ is safe, but all $U$-neighbours of $y$ have the second colour. The other case returns $x$. Equivalently both returns work at once in the two separate selections, giving a combined size of $2C+1$.

Thus joint insolvability by itself cannot distinguish a first failure. One can even shrink $X$ to any subset of $U$ hitting all sets $f\cap U$ for original conflicts $f$ containing $x$ inside $H\cup U\cup V+x$, and similarly for $Y$ inside $H\cup U\cup V+y$. Each such set is nonempty. Subsets of the original anchors remain disjoint.

## 2. Every pair projection exposes actual simultaneous blockers

For each projected constraint choose **any one** pair with one end in $U$ and one in $V$. Let $J$ be the bipartite graph of these pairs. A solution of the joint problem is equivalent to a choice for which no component meets both anchor sets. Indeed a nonmonochromatic constraint always has a mixed pair of different colours. Conversely orient the two shores of each component consistently with the anchors. The choices can vary independently even for constraints coming from different triangles sharing an edge.

Every independent set of $J$ is safe with $H$. For $D\subseteq U$ put $F=N_J(D)$. Then
$$
       H\cup D\cup(V-F)\text{ is safe},\qquad |D|-|F|\le1.            \tag{1}
$$
Conversely any safe selection containing $H$ in this ground set is independent outside $H$ for some projection. For each forbidden set choose a mixed pair incident to an omitted variable.

A matching saturates $V$, since a deficient subset could replace its neighbours in $U$ and exceed the cap. Fix such a matching, start from its one free $U$ point, follow unmatched edges to $V$ and matching edges back. Let $D,F$ be the reached sets. Then $F=N_J(D)$ and $|D|=|F|+1$. Every $u\in D$ can be made free by reversing an alternating path. Every deficient $U$-set must contain each such $u$, since a matching leaving $u$ free saturates its complement. Hence $D$ is the unique smallest deficient set of this projection, independent of the matching.

The selection in (1) is a **single actual top**. It blocks $x$ and $y$, each by a forbidden set using at least one member of $D$. In particular $D$ meets both anchors, even with the shrinkage in section 1. Each point of $D$ can root a spanning tree on $D$ whose edges are two-step paths through distinct points of $F$. Use a matching freeing that root and take first discoveries in the alternating search. This is stronger than just one path between the anchors.

## 3. Reduce over all projections

Call $D\subseteq U$ minimal if some $F\subseteq V$ gives a top
$$
               K=H\cup D\cup(V-F)
$$
and no proper subset of $D$ does so with **any** omissions from $V$. Necessarily $|D|=|F|+1$. Each such pair is exposed by a projection in section 2. Choose pairs making $K-H$ independent. Then $N_J(D)\subseteq F$, equality follows by (1), and the smallest deficient subset is all of $D$ by minimality. A single convenient projection need not list every minimal possibility.

Freeze $H'=H\cup(V-F)$ as common and project again on $D,F$. Now $H'\cup D$ is a top and $H'\cup F$ has size $C-1$. This is an ambient comparison. The new top need not avoid tips or survive the two-vertex opening.

* **Unique colouring up to reversal.** Any proper two-colouring gives one top after adding $H'$ to each class. Minimality forces the larger class to contain all of $D$, leaving room for no point of $F$.
* **Strict Hall condition for every projection.** For nonempty $B\subseteq F$, adding $B$ to $K$ requires dropping at least $|B|+1$ points of $D$ if $H'$ stays fixed. Fewer than $|B|$ would exceed the cap, and equality would give a top with fewer $U$ points. In every new pair projection deleting the neighbours of $B$ suffices. Thus $|N(B)|\ge |B|+1$, and a perfect matching to $D-u$ exists for every $u\in D$.
* **Actual blockers.** For each $v\in F$, list the subsets of $D$ left by its conflicts in $K+v$ after removing $v$ and $H'$. These singletons and pairs have transversal number at least two by the preceding argument. In a $K_4$-free graph there must be two disjoint members. Otherwise an intersecting family without a common point consists of the three pairs of a triangle, which with $v$ would give a four-clique.

The last test uses actual conflicts, not just adjacency. For general $B$ the same transversal lower bound $|B|+1$ holds for all conflicts inside $K\cup B$ projected onto $D$.

## 4. Competing minimal sets force triangles

Take two minimal pairs $(D_i,F_i)$ with *distinct* $D_i$ for this same $S,T$. Put $g=|D_1\cap D_2|-|F_1\cap F_2|$. Form
$$
 K_-=H\cup(D_1\cap D_2)\cup(V-(F_1\cap F_2)),\qquad
 K_+=H\cup(D_1\cup D_2)\cup(V-(F_1\cup F_2)).
$$
Their sizes are $C-1+g$ and $C+1-g$ respectively.

Every conflict in $K_-$ is a triangle using one point of $F_1-F_2$, one of $F_2-F_1$, and one shared $D$ point. Indeed it must escape both original tops, and $H\cup V$ is safe. Project each triangle to the pair in the two $F$ differences. A vertex cover removes all conflicts. The result contains $H$ and its $U$ part is a proper subset of $D_1$ by incomparability, so its size is at most $C-1$. Thus the bipartite graph of these pairs has matching number at least $\max(0,g)$.

In $K_+$ every conflict instead uses a point of each $D$ difference and one point of $V-(F_1\cup F_2)$. Covering the pairs in the two $D$ differences leaves size at most $C$, giving matching number at least $\max(0,1-g)$. These use the ordinary bipartite matching and cover equality. Matched pairs can share third points.

At least one direction is compulsory. In particular if all projected constraints are binary, the minimal $D$ is unique. The two directions distinguish which triples can prevent the two choices from being combined.

## 5. A parametric obstruction to using only binary constraints

Use the [icosahedral module numbering](forced_shores.py). At edge $01$ take
$$
             T=\{2,4,6,7,9,11\},\qquad S=\{0,1,4,6,8,9,11\}.
$$
The module has rank six, $T$ survives deleting both endpoints and avoids the tips, and $S$ survives erasing the mark. The mixed triangles are $2,8,9$ and $7,8,9$. These finite facts are checked in the accompanying script.

For $r\ge1$ replace 9 by two nonadjacent copies with the original neighbours and join them by a path with $2r$ new internal points of degree two. The graph stays $K_4$-free. Old bare and marked statuses on corresponding edges persist, and all path edges are bare. Replace 9 in $T$ and $S$ by opposite alternating classes of the path, including one copy in each. The two deletion checks persist since the copies duplicate every old tip involving 9, the deleted endpoints are unchanged, and neither selected path class contains a path edge.

The rank is $6+r$. With neither copy one can select at most $r$ internal points and six old points. With a copy, collapse all selected copies to 9 in the old graph. At most $r+1$ path points including the copies were selected, so this costs at most $r$ points. The extended $T$ attains the bound.

After projection the only binary constraints are the path edges. Neither anchor 2 nor anchor 7 lies on the path. The two copies must have opposite colours. The two triangles through 2 and 8, one per copy, therefore force 2 and 8 opposite, and likewise 7 and 8. This forces the two anchors equal. Thus binary reachability alone fails at arbitrary length for genuine erasure witnesses and intrinsic tip-avoiding tops.

This family cannot be a first failure. The internal points are unmarked, excluding the zero-label endpoint. Also deleting the entire path including both copies costs $2r+2$, leaving rank at most six. The [inherited four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) pays at least $4r$ for this drop.

## 6. Keep the new top eligible for the same opening

In the zero-label case there is a second reduction which preserves the actual witnesses required of $T$. Fix $S$ first. Among all intrinsic tops of $G-\{x,y\}$ avoiding all common neighbours, choose $T$ maximizing $|T\cap S|$. The pair test ensures the family is nonempty. Put $I=V\cap N(x)\cap N(y)$, $k=|I|$, $V'=V-I$. Thus $|U|-|V'|=k+1$.

Recompute the forbidden sets in $G-\{x,y\}$, **without deleting the tips from the graph**. They are forbidden as selections here but may still be supports. Both $H\cup U$ and $H\cup V'$ are intrinsically safe. The second assertion uses the supports outside $S$ in the edge-erased graph. Thus every projected constraint still meets both shores. Any newly bare edge in this system must run from $U$ to $V'$.

For every nonempty $B\subseteq V'$,
$$
 \min\{|P|: P\subseteq U,\ (T-P)\cup B\text{ intrinsically safe}\}\ge |B|+1.
$$
A cheaper exchange would exceed the cap or improve the overlap with $S$ while remaining eligible. In particular each non-tip candidate has two disjoint intrinsic blockers on $U$ by section 3. Every pair projection has strict Hall expansion on $V'$, even with one arbitrary $U$ point removed. Matching $V'$ leaves $k+1$ free roots. Alternating search from all roots reaches all of $U$, since otherwise the unreached matched $V'$ points would have neighbours only among their equally numerous unreached partners, violating strict expansion. First discoveries give a spanning forest with one tree per free root, counting isolated roots.

**Interaction with the original joint test.** For this maximizing $T$, every ambient top $H\cup D\cup(V-F)$ different from $T$, including those exposed by section 2, must select a tip in $I$ or contain a newly bare edge from $D$ to $V'-F$. Otherwise it is an eligible improvement. Such a lost support is specific: its two ends were both neighbours of one deleted endpoint and have no remaining common neighbour. The tip avoidance of $T$ makes that endpoint unique. In particular every proper reduction in section 3 requires one of these two exceptions. The intrinsic forest need not connect the two anchor sets by itself.

## 7. Scope and checks

Run [joint_precolouring.py](joint_precolouring.py) with assertions enabled. At the fixed module top it checks all 14 erasure witnesses, 146 original pair choices, 14 minimal pairs and 22 reduced pair choices. It also checks 50 intrinsic projections and their reductions with the witness tips excluded from the variables. Two abstract projected systems exercise the two directions of section 4 without assuming graph realizations. The script checks the path construction for $1\le r\le7$ with direct rank checks through three. The arbitrary-length arguments are paper proofs.

The joint problem is already insoluble from the ambient cap and the two endpoint returns. The actual opening can enforce strict expansion away from the witness tips, but tip returns and support losses can still separate that forest from the ambient anchored exchange. No compulsory mark descent follows here.
