# Common tips paid by actual selections

[CommonWitnesses](CommonWitnesses.md) counted all common neighbours of two copies. For a matching of pool edges whose tips lie outside the pool, the list can be restricted to tips that are used **at both ends in actual failed installations**. Even then two entries per list may be discarded independently before applying Hall. At zero slack there is a sharper description by transversals of demands. Both families come from maxima of one fixed graph one vertex below the relevant extremal order.

## 1. Statement

Use the [order and price convention](CommonWitnesses.md#1-a-finite-order-formula). In one maximum-order first failure at the least failing cap $C$, delete $k$ points, leaving $H$. Conflicts are bare edges and triangles intrinsic to $H$. Use integral prices. Suppose for every safe $U$ and $0\le q\le\min(u,|U\cap A|)$ we have
$$
                    C-|U|\ge p(q)\ge d+q
$$
on a pool $A$. Set $n=L(C)$, $B_0=0$, $B_d=n-M(C-d)$ for $1\le d\le C$, and $\sigma=k-B_d-u\ge0$. Here $M$ is triangle-free Ramsey order. Take a matching $\mathcal L$ of $t$ edges in $H[A]$ with
$$
        t\le u,\qquad u+t\le |A|,\qquad
        D_{xy}=N_H(x)\cap N_H(y)\subseteq V(H)-A\quad(xy\in\mathcal L).
$$
In particular the last condition is automatic on a pool safe in $H$, as obtained at tight linear price in CommonWitnesses when $|A|\ge u+1$ and $\sigma=0$.

For $e=xy$ let $W_e\subseteq D_e$ consist of the tips $v$ for which the following path exists
$$
                    z_x,\ x,\ y,\ z_y\quad\text{in }H[N_H(v)].
$$
Here the four points are distinct and we do not exclude an edge $z_xz_y$. Section 2 restricts $W_e$ further to tips with actual records on both sides. For either version, remove **any two or fewer** elements separately from each $W_e$. The remaining lists have distinct representatives for at least $t-\sigma$ edges. Equivalently, for every submatching $\mathcal I$ and exterior set $Z$,
$$
             \boxed{\quad
              |\{e\in\mathcal I:|W_e-Z|\le2\}|\le \sigma+|Z| .
             \quad}                                                    \tag{1}
$$
Indeed, use the deleted entries as the points outside $Z$ for the forward implication. Conversely take $Z$ to be the union of the trimmed lists on a submatching and apply Hall with $\sigma$ common dummy options.

This is a test of simultaneous availability of distinct original tips. The records justifying different options need not be jointly realizable. We never combine the old parts of two excesses.

## 2. Making the lists and proving the bound

The following finite procedure specifies the smaller lists. Its universal choices are for the proof, with no order-by-order search required.

Take any $h$ matched edges, fill their $2h$ endpoints to $u+h$ labels $S\subseteq A$, and double each label once by independent twins with complete adjacency over edges. Choose any $Z\subseteq V(H)-A$ with $h>\sigma+|Z|$ and delete it. For each selected edge $xy$ and surviving tip $v\in D_{xy}$, withdraw exactly one of $x'v,y'v$ from the copies, independently across incidences. Say the chosen endpoint **loses** $v$. Keep every other contact. The matched edges between copies are now bare, since no tip lies among the pool labels. Projection of edges to $H$ precludes four-cliques and the creation of tips for original bare contacts.

The order exceeds $n-B_d$ so every assignment has a safe selection of size $C-d+1$ by maximum order or smaller-cap comparison. Fix just one per assignment. Write $U$ for its old part, $J\subseteq S$ for its selected copy labels, $j=|J|$. Then
$$
              1\le j\le u,\qquad C-|U|=d+j-1.
$$
Indeed $U$ is safe in $H$, and at most one copy per matched edge occurs. The upper bound on $|U|$ uses $p(0)$.

**Choosing the labels to restore.** Put $q=|U\cap A|$. Necessarily $q<j$ by the price. From the $j$ distinct blocks represented by the sites (each matched pair is one block, each filler a singleton) at most $q$ meet $U$. Choose $j-q$ of the remaining sites and let $X$ be their labels. In particular if we restore $x$ from a matched edge $xy$, then $y$ is absent from $U\cup X$. We need only the count $j$ in the pool. Insisting on restoration of every missing site label could leave its mate present.

**Extracting a record.** In $U\cup X$ every original conflict is a triangle. Represent $X$ by its selected copies. Each such triangle must lose some contact $x'v$ with $x\in X$, $v\in U-A$ a lost tip for the matched edge $xy$. Assign the triangle to one such loss. The third point $z\in U\cup X$ is different from $y$ by the choice of blocks. It is not a common tip of $xy$, since two adjacent common tips would form a four-clique. In particular $z,x,y$ is a path inside $N_H(v)$.

For a triangle $xvz$ assigned to $x$ its payable set is $\{v,z\}-A\subseteq U-A$. If at every $x$ one point suffices to hit its nonempty family, remove those points from $U\cup X$. The surviving safe set has $j$ pool points and size at least $|U|$, contradicting the price. At some $x$ there must therefore be two disjoint payable sets. Indeed each has a tip in $D_{xy}$ and at most one other point outside $D_{xy}$. A pairwise intersecting family of such sets has a common point, by the singleton case or the star property of a bipartite graph with matching number one.

Choose just one such pair. Record the two distinct tips $v_1,v_2$ as an edge of a graph $L_{xy,x}$, together with this one selection and its two triangles. Both tips were lost at $x$. The two triangles may share a third point in $A$. This proof uses the same idea of charging two losses as [DoubleLosses](DoubleLosses.md), with the payable sets now chosen to preserve the pool count.

**Local assignments.** Accumulate these records for the indicated choices of submatching, filling, deletion and ownership. The smaller $W_{xy}$ consists of tips incident with records in both $L_{xy,x}$ and $L_{xy,y}$. These satisfy the path condition since the two third points are respectively adjacent to $x$ and $y$ and neither can see both. For each pair the loss assignment must avoid a monochromatic edge in its corresponding colour, that is, avoid losing both ends of a record at the endpoint that supplied it.

If (1) failed, select $h>\sigma+|Z|$ of the indicated pairs and fill as above. On each pair give every surviving tip outside $W_{xy}$ a loss colour in which it has no incident record. Split the at most two remaining tips between the colours. No record is lost in its own colour. Yet this very assignment supplied a violated record on some selected pair. This proves (1), even with arbitrary choices of witnesses in the procedure.

More generally each pair may discard any subset of $W_{xy}$ admitting a valid loss assignment on its internal records before taking the distinct representatives. In the Hall proof delete the union of the remaining lists of a deficient submatching. Outside this deletion use the prescribed assignments and give one-sided tips their unused colour. Thus even a large bipartite region of the union of the two record graphs costs nothing. For example, remove all but a minimum odd-cycle transversal in that union on $W_{xy}$. These transversals, independently chosen, must still supply the distinct representatives.

## 3. Exact demands at zero slack

Now $\sigma=0$. Fix a single edge $xy$ as above and **any** $u-1$ fillers $F\subseteq A-\{x,y\}$. In the fixed graph $P$ double just $F$ by full twins. It has order $n-B_d-1$ and rank at most $C-d$. Every maximum of size $C-d$ projects to a safe $U$ with
$$
            U\cap A\subseteq F,\qquad C-|U|=d+q=p(q),
                \qquad q=|U\cap A|\le u-1.                            \tag{2}
$$
Indeed a maximum takes both representatives of every represented filler by twin symmetry and safety of full lifts. With $a$ repeated labels the deficit is $d+a$, so even one more pool label contradicts the price at $a+1$. Conversely all sets in (2) lift to size $C-d$.

For every tip split on the pair, install $x',y'$ with the assigned losses on $P$. The two sites are adjacent by a bare edge, so an excess uses exactly one of them and a maximum of $P$. In particular these maxima exist. For such an excess at $x'$ take the projected $U$. Every original blocker of $x$ on $U$ is a pair $vz$ with $v$ a lost common tip and $z$ a neighbour of $x$ outside $D_{xy}$, since all other contacts were kept and $y\notin U$. Write $D_x(U)$ for the set of these participating tips. It has at least two elements. Indeed even deleting one point outside $A$ cannot admit $x$ by the price at $q+1$. More precisely, hitting the blockers outside $A$ costs at least
$$
                      1+p(q+1)-p(q),
$$
by inserting $x$ after the payment. Each tip hits all its own blockers. Define $D_y(U)$ similarly using excesses at $y'$. Keep only demands witnessed by actual excesses, allowing all splits.

Let $\mathcal D_x,\mathcal D_y$ be these two families. Every partition of the tips has a demand contained entirely in the loss side of its own endpoint. Thus **every transversal of $\mathcal D_x$ contains a member of $\mathcal D_y$**, and conversely. To see this, give the transversal as losses to $y$ and its complement to $x$. In particular, on any minimal transversal $B$ of $\mathcal D_x$ there is one $y$-maximum demanding only tips of $B$, and for every tip $v$ of this demand there is an $x$-maximum whose demand intersects $B$ exactly at $v$. These are maxima in the same $P$, possibly different selections and splits. A demand contained in the losses is only a necessary test for that selection since removing contacts can create additional bare edges.

If $p(q)>d+q$ for $1\le q<u$, only the zero-count level can supply these witnesses. Then $p(0)=d$ is necessary, every witness is an old maximum of size $C-d$ avoiding the entire pool, and $|D_{xy}|\ge 2(1+p(1)-p(0))-1$ by splitting. In particular the strict price at zero as well would already preclude the tight configuration.

## 4. Arbitrarily large lists that fail the new test

Modify the [shared point control](CommonWitnesses.md#4-a-shared-point-defeating-separate-distance-tests) for any $r\ge2$. Before attaching private leaves, give **every unordered pair of pool points** $m\ge3$ fresh auxiliary common neighbours, each seeing precisely those two pool points. Give these auxiliaries private leaves too. Use the same banks and put $C=D+4r$ with the enlarged auxiliary count $D$. The added points create no four-clique. They can always be replaced by their leaves for the lower bound, and contribute at most one point per auxiliary-leaf pair for the upper bound. All original pool edges retain tips. Thus the old formula for the maximum at exactly $j$ pool points remains
$$
                   D+j+\max(4r-2j,r).
$$
Again $u=k=r$, $d=0$, $p(q)=\min(q,r)$ is exact for the at-least price. Every matching passes the earlier ordinary-twin Hall test with $m$ private choices per pair. Even the earlier shore choices are forced to be full by the odd cycle in each nontrivial pool link component and the compulsory isolates.

For a pool edge $xy$ none of the new tips has an extension on either side of $xy$ in its neighbourhood. Of the old tips only the central point $w$ has extensions on both sides. The last internal point on the path from $w$ to $y$ in the link of $x$ has an extension only on the $x$ side, and conversely on the reverse path. Thus $|W_{xy}|\le1$ even for the path test. One pair and $r-1$ fillers already give a gain by the construction of Section 2.

In fact double the entire pool and split the tips on all $r$ matched edges arbitrarily. The copies contribute at most $r$ points. When the right bank is used the bound is $D+2r+r+r=C$. With the left bank, every represented pool label excludes two distinct bank points by retained bare contacts and contributes at most two points. Thus the output gains $r$ over the bill. This family is below first-failure order.

## 5. Realizing arbitrary demand families below order

The duality in Section 3 cannot by itself exclude the obstruction, even with the exact price at every count. Fix **any** $k\ge1$, a set $D$ of at least four tips and two nonempty families $\mathcal B_x,\mathcal B_y$ of subsets of $D$ of size at least two. We construct a control with $A=\{x,y\}\cup F$, $|F|=k-1$, having just the pool edge $xy$. Thus the intrinsic pool rank is $k$. For some cap $C$ the exact at-least price is $\min(q,k)$ through $k+1$. In the installation doubling $F$ and splitting the common tips of $x',y'$, an excess at $i'$ occurs **if and only if** its losses contain a member of $\mathcal B_i$. For clutters these are exactly the minimal demands.

Use an incompatibility between two nonadjacent points to mean two internally disjoint three-edge paths between them with fresh internal vertices. All path edges are bare. For either path one internal point can be selected unless both terminals occur, in which case neither internal point can be taken. Thus after crediting one constant per path, a violated incompatibility costs two. Whenever a terminal can be dropped without leaving the prescribed pool pattern, dropping it saves more than its cost in the resulting count.

Build the following graph.

* Join each tip to $x,y$. For each $i=x,y$ and $v\in D$ make a point $z_{iv}$ seeing $i,v$ and give it a private bare neighbour $a_{iv}$. Add a point $b_i$ seeing $i$ and every $z_{iv}$ on that side, with a private leaf at $b_i$. This keeps $i'z_{iv}$ supported even when $i'v$ is withdrawn.
* On side $i$ use two separate banks, each with one state per $B\in\mathcal B_i$. Make all distinct states within each bank incompatible. Make a state $B$ incompatible with $a_{iv}$ for every $v\in B$. Give each filler two private bare leaves.
* Call the nonpool points specified so far, except path interiors, the first region. With no pool points selected its maximum contribution after the path constants is
  $B_0'=|D|+2|D|+2+4+2(k-1)$.
  This counts all tips, one per $z,a$ pair, one per $b_i$ and leaf, one per bank and all filler leaves. The bound is attained with all $z$ points and the leaves at the $b_i$. Add a second independent region of $B_0'-2k-1$ points and make each incompatible with every point of the first region.

The graph is four-clique-free. The only triangles are $xyv$, $ivz_{iv}$ and $ib_i z_{iv}$. Put $C=B_0'$ plus all path constants. For any fixed pool pattern one can optimize using no violated incompatibilities, since both terminals of every incompatibility are outside the pool. The two regions can therefore be treated separately.

With $q$ pool points present the first region loses at least $2q$. Each chosen filler costs two leaves. If just one endpoint $i$ occurs, either both of its banks are empty or some chosen state forces at least two distinct indices where the tip or the corresponding $z$ is absent, with $a$ disallowed. If both endpoints occur all tips are absent. With neither endpoint present the bound for fillers is attained. The second region gives deficit $2k+1-q$ including the pool points, attained for every pattern. Thus at counts up to $k-1$ use the fillers, and at $k+1$ use the second region. This proves the asserted at-least price. Full doubling of $A$ exceeds cap by one.

After doubling just $F$, the second region cannot support a maximum and neither endpoint occurs in a maximum. Every maximum uses all tips, one point per $z,a$ pair and one state per bank. Thus the indices with $z_{iv}$ selected contain a member of $\mathcal B_i$. An excess at $i'$ must lose all these tips, by the triangles at the site. Conversely for a prescribed $B$ choose its state in both banks of side $i$, select $z_{iv}$ exactly on $B$ and $a_{iv}$ elsewhere on that side. On the other side select all $z$ points, with arbitrary states. Use the $b_i$ leaves on both sides, all tips, all filler leaves and one available internal point per path. This maximum takes $i'$ if its losses contain $B$. Every retained site-tip edge has the old opposite endpoint as a tip, and the selected site-$z$ edges have the unselected $b_i$ as a tip. No other site contact is selected. This verifies sufficiency even after the changes of bare contacts.

For example both families may consist of all two-element subsets of $D$. Every split fails. The controls lie far below Ramsey order, since the number of path interiors is twice their contribution to $C$ and total order is $O(C)$, whereas $M(C)=\Omega(C^2/\log C)$. In particular they show the limitation of the local two-site test, with no claim that other recoveries fail.

There is also a local order obstruction to realizing these choices by private switches in Section 3. Put $c=C-d$. In the actual $P$, any independent set $I$ of $s$ points satisfies
$$
              |N_P[I]|\ge n-B_d-1-M(c-s)\ge M(s)-1
                \qquad (1\le s\le c).
$$
After deleting the closed neighbourhood all of $I$ can return, so smaller-cap comparison gives the first bound. Disjoint union gives the second. In particular $s$ independent points of degree at most two require $M(s)\le3s+1$. The path construction supplies arbitrarily many such points even after doubling the fillers, by taking one internal point from each path between the two regions. A realization close to extremal order would have to share the cost of enforcing the choices differently.

[Checks](tip_records.py) test the installations, path filter and the realization after accounting for the path interiors. A universal argument still has to use order or other global constraints to exclude these demand patterns in a first failure. These are paper proofs.
