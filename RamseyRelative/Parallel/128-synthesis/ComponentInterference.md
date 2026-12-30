# Interference across components at arbitrary deficit

Fix a nonempty safe selection $T$ in one minimum-marked first failure, $|T|=C-d$. The components below are those of the spanning graph $K_T$ of all adjacencies between $T$ and its complement. All ranks and forbidden sets are frozen in the original graph $G$. We use the [erasure witnesses and order inputs](CrossingErasures.md) there, in particular $|G|=M(C)+1$, $C\ge13$, $M(0)=0$ and $\Delta_a(C)=M(C)-M(C-a)$.

**Main conclusion.** A single graph of conflicts on vertices outside $T$ works for every grouping of the components. Even after retaining just one forbidden set per minimal excess of local replacements, every cut with $p>0$ selected vertices on its less populated side has a matching of size at least $p+2$ across it. At equality a minimum cover is confined to a smaller side. The bound concerns different possible replacements. It does not put all the matched edges in one selection.

## 1. The component ledger

Write $t_W=|W\cap T|$ for any union of components. Every neighbour of a selected vertex lies in its component. Indeed an edge within $T$ has a supporting tip outside $T$ giving a two-edge path. Consequently any safe selection in $W$ combines with $T-W$, giving
$$
 t_W\le s(W)\le t_W+d,\qquad
 |W|\ge 1+\Delta_{t_W}(C)\quad(t_W>0).
$$
The price follows by applying the upper rank bound to the complement and smaller-cap comparison there. If $t_W<C-d$ we also have $|W|\le M(t_W+d)$. The union of the components disjoint from $T$ consists of isolates of $K_T$, has rank at most $d$ and order at most $M(d)$. They may have edges in $G$.

For a selected marked vertex $v\in W_i$ the [singleton frontier](CrossingErasures.md#paying-for-the-frontier) gives
$$
 \Delta_1(C)+1\le\deg_G(v)\le s(W_i)\le t_i+d.
$$
Its neighbourhood is safe by $K_4$ exclusion and the common tip $v$. One may replace the extra one by the largest number of tips on an incident mark in its fixed erasure witness. At any vertex even without a mark, deleting the closed neighbourhood leaves rank at most $C-1$, giving degree at least $\Delta_1(C)$.

Thus at the [global zero-label endpoint](DepthRefinement.md#5-what-a-zero-label-maximum-would-force), where every vertex is marked, the number of components meeting $T$ is at most
$$
 \left\lfloor\frac{C-d}{\Delta_1(C)+1-d}\right\rfloor
 \quad\text{when }d<\Delta_1(C)+1.
$$
There is also a price for each selected component with $t_i\le C/2$. The ordinary merge gives $|W_i|\ge M(t_i)+t_i+2$. Thus even deleting any $t_i+1$ points cannot destroy all local gains over $t_i$. This is true even for intrinsic safety on the remaining piece, by smaller-cap comparison.

## 2. Compress the replacement choices once

For $P\subseteq V-T$ define
$$
 f(P)=\sum_i\big[s((T\cup P)\cap W_i)-t_i\big].
$$
Keep only inclusion-minimal $P$ with $f(P)>d$. This score permits a different choice of omitted selected points in each component. Those choices maximize local ranks only.

* Each retained $P$ has score $d+1$, since deleting a point decreases the score by at most one. Every maximizing tuple uses every member of $P$, by minimality. Each touched component has strictly positive gain, since otherwise one could revert that component to its part of $T$.
* A maximizing tuple has total size $C+1$. Its union contains a forbidden set crossing components. Such a conflict is wholly in $P$, since any forbidden set meeting $T$ is confined to one component. Conversely every forbidden set in $P$ crosses components, by local safety.

For each retained $P$ choose **any one** forbidden set in it. On the components it touches keep a tree, represented by actual edges of that set. A bare edge contributes itself. A triangle on two components contributes any one crossing edge. A triangle on three contributes any two edges. Let $H$ be the union on $V-T$. Make these choices before selecting cuts. A single edge of a three-component triangle could be internal to a later grouping separating off its third point.

**Relation to fixed erasures.** If a mark $e$ crosses components, $P_0=S_e-T$ has score at least $d+1$ by local safety. Trim to any retained $P\subseteq P_0$. Every possible chosen conflict in it is an original triangle on $e$. In particular both ends survive trimming. Across every grouping separating those ends the tree still crosses. This applies simultaneously to all erasures even if several trim to the same $P$. No particular edge of the tree is required to be $e$.

## 3. A cover forces a rank allocation

Group the components into blocks $B_i$. Let $Z\subseteq V-T$ cover all edges of $H$ running between blocks. Then
$$
                   \sum_i s(B_i-Z)\le C.                         \tag{1}
$$
Otherwise take a local maximum in each residual block and let $P_0$ be their combined points outside $T$. Restriction to the original components gives $f(P_0)>d$. Trim to a retained $P\subseteq P_0$. Its chosen forbidden set cannot be inside one block, since the original block choices were safe. Its tree crosses blocks and avoids $Z$, impossible. This proves (1) even for groupings chosen after seeing $H$.

Suppose at least two blocks meet $T$. Put $u_i=t_{B_i}$, $n_i=|B_i|$. The ranks in (1) are at least $u_i$ and all strictly below $C$. Distribute any unused cap to reach ranks $u_i+r_i$ summing to $C$. Smaller-cap comparison forces the simultaneous inequalities
$$
 \sum_i r_i=d,\qquad r_i\ge0,\qquad
 |Z\cap B_i|\ge [n_i-M(u_i+r_i)]_+.                              \tag{2}
$$
Thus even a cover concentrated on a few blocks has to pay for one common allocation. Nonnegative integer allocations suffice. The empty baseline blocks can be grouped arbitrarily or left separate.

For a split $W,R$ write $t=t_W$, $u=t_R$, $p=\min(t,u)>0$. By bipartite matching and vertex cover duality applied just to $H[W,R]$,
$$
 \nu(H[W,R])\ge
 \min_{0\le r\le d}\big([|W|-M(t+r)]_+ + [|R|-M(u+d-r)]_+\big)
 \ge p+2.                                                       \tag{3}
$$
Indeed with $a=t+r$, $b=u+d-r$, the sum of positive parts is at least
$M(C)+1-M(a)-M(b)\ge\min(a,b)+2$ by the ordinary merge. The larger rank is at least three. No monotonicity of Ramsey jumps is used.

**Equality.** If a cover costs $p+2$, then $\min(a,b)=p$. Say $a=p$, forcing $t=p$ and $r=0$. The component price gives
$$
 |W|\ge 1+\Delta_p(C)\ge M(p)+p+2.
$$
Thus all $p+2$ cover points lie in $W$, both residual orders are full, and the merge is tight. The symmetric alternative requires $u=p$. In particular any cover meeting both sides costs at least $p+3$. With $t<u$ and equality the cover of minimum size is unique, consisting of every vertex on the $W$ side incident to a crossing edge of $H$. Every nonempty subset of that cover has strictly more neighbours across the cut than its size, since otherwise replacing it by its neighbours gives another cover of no greater cost.

The matching is vertex-disjoint on its displayed endpoints. Third tips can repeat. Equivalently one can first choose just one crossing edge per retained conflict crossing a *specified* cut, discarding trees internal to that cut. The same proof gives (3) for this thinner bipartite graph, hence a matching using distinct retained sets. This last thinning can depend on the cut.

## 4. What a single switch must reach

There is a more local test that uses the very same $H$. Take a safe choice $U$ in a union $W$ with $|U|=t_W+g$, $0\le g\le d$, $t_W+g>0$. Put $A=U-T$. For every union $B$ of other components set $Z_B=B\cap N_H(A)$. Then
$$
 s(B-Z_B)\le t_B+d-g,\qquad
 |Z_B|\ge [|B|-M(t_B+d-g)]_+.                                    \tag{4}
$$
Indeed combine $U$, a hypothetical larger choice in $B-Z_B$, and the old selected points elsewhere. Excess again gives a retained subset of the combined additions. Its chosen conflict must cross between $A$ and the additions in $B$, impossible for its tree. The rank bound is below $C$ since $t_W+g>0$.

For disjoint such blocks $B_i$ this gives an interference test with an upper bound as well. Assign each point of $Z_{B_i}$ to one of its neighbours in $A$. For every subfamily $I$,
$$
 \sum_{i\in I}[|B_i|-M(t_{B_i}+d-g)]_+
 \le \sum_{v\in A}\min\{C-\deg_{G[W]}(v),\ |N_H(v)\cap\bigcup_{i\in I}B_i|\}.
$$
This uses safety of each full neighbourhood. One may also group the blocks before applying (4). When $g=d$, each untouched selected component with $t_i\le C/2$ requires at least $t_i+2$ distinct contacts and every untouched isolate must be reached. Thus it is insufficient merely to obstruct one competing maximum in each component.

### Apply both endpoint choices to the same witness

For a mark $e=xy$ crossing components put $h_i=|S_e\cap W_i|-t_i$. These numbers are nonnegative. Indeed replacing one component by its part of $T$ in a top obtained by dropping an endpoint **outside** that component is safe, so the top cannot gain. Both endpoint components have positive gain, by combining the witness on the complement of that component with its old selected points. The gains sum to $d+1$.

Let $W$ be the union of the positive components and $A=(S_e\cap W)-T$. Both $(S_e\cap W)-x$ and $(S_e\cap W)-y$ attain gain $d$. Consequently for every union $B$ of zero-gain components,
$$
 \min_{z\in\{x,y\}} |B\cap N_H(A-\{z\})|\ge |B|-M(t_B).
$$
In particular, writing $D=B\cap N_H(A)$, the number of contacts in $D$ owned solely by either specified endpoint is at most $|D|-|B|+M(t_B)$. At exact cost neither endpoint can have a private contact there. All these restrictions hold for both choices in every crossing erasure, even when many tips occur.

For an endpoint component $W_i$ itself, use the witness on $W-W_i$ without dropping any other point. Its gain is $d+1-h_i$ and it is safe because it omits one endpoint. Hence at least $[|W_i|-M(t_i+h_i-1)]_+$ contacts are required in $W_i$ from $A-W_i$. In particular unit-gain endpoint components face the same full price as idle ones.

## 5. Scope and checks

The compressed graph can be chosen adversarially to try to violate any one of these tests. For example a cut cover cheaper than (3) is enough to exclude the proposed selection in a first failure. The tests constrain all possible local replacements, including ones outside the fixed witness list. Restricting the construction to erasures alone would invalidate the trimming argument. A connected $K_T$ has no nontrivial component cut, and in the disconnected case a sufficiently distributed set of conflicts may pass the bounds. No universal descent follows here.

Run [component_interference.py](component_interference.py) with assertions enabled. On all labelled five-vertex $K_4$-free graphs it checks minimality, local safety and the cover implication for every split of disconnected selections and every deletion outside the selection. It also checks the fixed-switch bound on the complementary block. The run gives 11,361 selections, 5,260 minimal addition sets, 20,240 forced cut tests and 37,420 fixed-switch tests. It tests arbitrary choices of the representing trees without enumerating their Cartesian product. These are local checks. The order, degree-price and equality conclusions are paper proofs using the same inherited comparison as [Crossing erasures ?6](CrossingErasures.md#6-rigidity-at-partition-gap-one).
