# Spending the insertion and the pool price separately

[ShallowCover](ShallowCover.md) cannot merge full neighbourhood rows even across one common neighbour. Here a priced label is **removed**. On returning, it supplies one unit from insertion and another from the pool price. We can assign these units to different Ramsey graphs, with different partners and different missing contacts. In particular an intersection can be left in place and assigned in opposite directions. Larger intersections can be paid for once across the entire installation.

The distinction between prices matters. Section 4 of ShallowCover assumes the linear price on **all** selections. This already implies $|A|\le k$ by doubling all labels. Its sublinear conclusion under further hypotheses can improve that bound. The [original eligible pool](PoolOrder.md) only has the price through the intrinsic pool rank, which can be smaller than the number of pool vertices in a selection. The theorem below works with this truncated hypothesis.

## 1. Two positions per label

Take a four-clique-free graph of maximum order $n=L(C)$ at the least failing cap and an intrinsic remainder $H$ after $k$ deletions. Safety excludes triangles and bare edges. Use any pool $A$ and $1\le u\le |A|$ satisfying
$$
            C-|T|\ge\min(u,|T\cap A|)\qquad(T\text{ safe in }H).
                                                               \tag{1}
$$
For an eligible pool one can take $u$ equal to its intrinsic rank. Put $\sigma=k-u\ge0$ by ordinary doubling of $u$ labels. Write $g(t)=M(t)-2t$, where $M$ is triangle-free Ramsey order. Thus $g(1)=0$ and $g(2)=1$ by the pentagon and the elementary six-vertex Ramsey bound.

Choose an independent $I\subseteq A$ of size at most $u$, and any $B\subseteq A-I$ of size $u-|I|$. Choose a common payment $Z\subseteq V(H)-I$. Each $i\in I$ has two positions. For each position start with $N_H(i)-Z$ and optionally omit **one** further point outside $B$. If both positions omit points, these must be distinct and nonadjacent in $H$. Call the resulting sets rows.

Partition the positions into groups, of sizes $t_j$. Within each group require the following.

* The rows are pairwise disjoint and their union is safe in $H$.
* If a row at $i$ retains $v$ with $iv$ bare in $H$, then $v$ is isolated in this union.

Use the original statuses in $H$, including when a tip will be removed. No condition connects the groups except the omission rule at each label. Singleton groups always work for full rows.

**Theorem.** Every such choice satisfies
$$
                 \boxed{\displaystyle
             \sum_j g(t_j)\le \sigma+|Z|+|Z\cap B|.}                \tag{2}
$$
One may choose $B$ after $Z$ if the extra omissions avoid it. In particular with no extra omissions the surcharge can be reduced to $(u-|A-Z|)_+$.

### Proof

Delete $I$ and $Z$. Double each surviving label of $B$ by independent twins with complete adjacency over surviving edges. In every row replace each doubled point by its whole fibre. For each group reserve $t_j$ independent labels in a triangle-free extremizer of order $M(t_j)$, one for each position. Such a set exists since otherwise an isolate could be added. Install only the nonlabels as sites with their induced edges. Each site sees the union of the expanded rows of its neighbouring labels. Different site graphs have no edges between them.

The exterior projects to $H$. Any old bare edge of $H$ surviving on representatives remains bare because no row union contains it. Each union is triangle-free, even after expansion. Adjacent sites see disjoint rows by triangle-freeness on the reserved labels and disjointness within the group. Site edges are therefore bare, and no four-clique occurs. An edge of $H$ that lost all tips on deletion may acquire one again. This is why the projection uses $H$.

In a safe output selection let $U$ be the projection of the exterior part. It is safe in $H$ since its triangles would lift and original bare pairs stay bare. The exterior count is at most $|U|+|U\cap B|$. Call a position active if a selected site sees its reserved label. Selected sites in each group are independent and can take all unseen labels in the auxiliary graph. Thus the number of selected sites is at most the total active count.

A selected site enforces every retained original bare contact of its active row by isolation. It also forbids taking both ends of any edge within that row. Consequently a label with one active position can be returned after dropping at most its one omission from $U$. A label with both active positions can be returned for free. Every bare neighbour is retained somewhere, and an edge in the link missed by both rows would have to join the two omissions. Points in $Z$ are absent throughout.

Let $D$ be the labels with an active position, and $s$ the number with exactly one. Drop the union of the required omissions, at most $s$ points outside $B$, and insert $D$. Independence makes these insertions simultaneous. The resulting safe $T$ has size at least $|U|-s+|D|$ and contains at least $|U\cap B|+|D|$ pool points. This last demand is at most $u$, so (1) gives
$$
            |U|+|U\cap B|+2|D|-s\le C.
$$
The last two terms $2|D|-s$ count exactly the active positions. This proves cap preservation. The order is
$$
 n-k-|I|-|Z|+|B-Z|+\sum_j(M(t_j)-t_j)
       =n-\sigma-|Z|-|Z\cap B|+\sum_j g(t_j).
$$
Maximum order proves (2).

## 2. Two witnesses after two local withdrawals

Fix a matching of pairs on an independent $I$ with $|I|\le u$, with $B$ as above. Pay a fixed $Z_0$ outside $I$ making the two neighbourhoods of each pair together safe and each original bare neighbour isolated in that union, after removing $Z_0$. Intersections are allowed. For pair $e=xy$ write
$$
       D_e=(N_H(x)\cap N_H(y))-Z_0 .
$$
Independently set aside any independent $P_e\subseteq D_e-B$ of size at most two. Write $R_e=D_e-P_e$. For **every** submatching $F$ put $R=\bigcup_{e\in F}R_e$. Then
$$
           2|F|\le \sigma+|Z_0|+|Z_0\cap B|+|R|+|R\cap B|.          \tag{3}
$$
Indeed pay $Z_0\cup R$. For each chosen pair form two groups of size two, pairing the first positions and then the second positions. At most two shared points remain. If two remain, omit one at each end in the first group and reverse in the second. If one remains, omit it at opposite ends in the two groups. A retained point shared with another pair may have already been paid, which only helps. Use singleton groups elsewhere. Now apply (2).

Equivalently, give each remaining point one token and points of $B$ one extra token. Two requests per pair can receive distinct tokens from their own $R_e$, with at most $\sigma+|Z_0|+|Z_0\cap B|$ unmatched requests in total. Apply Hall with this many universal dummy tokens. For partial lists of requests it suffices to check both requests of every represented pair.

When the common points are exterior to $A$, no doubled tokens occur. At zero slack and zero preliminary payment every pair with an independent two-point choice therefore has at least **four** common neighbours. In fact at least four are necessary whenever the neighbourhood union is safe. Three common points would contain a nonadjacent pair, and with at most two common points at least one can be set aside if nonempty. This is stronger than the one-representative test of [CommonWitnesses](CommonWitnesses.md) in this clean setting. No claim is made for unclean pairs without paying for the indicated obstructions.

## 3. Exact cost for the same group twice

Take $t=|I|>0$. Fix $Z_0$ disjoint from $I$ making the **entire** union of the remaining neighbourhoods safe and every original bare neighbour isolated there. Keep these hypotheses even if some smaller row choices would work without them. Let $W$ consist of the remaining points with at least two users in $I$. Give $v$ cost $c_v=1+{\bf1}_{v\in B}$ and write $c(S)=\sum_{v\in S}c_v$.

On $I$ put one edge for each $v\in W-B$ with exactly two users, joining its users. Allow parallel edges. Choose a largest set of edges with degree at most two at every label, requiring also that any two chosen contacts incident at a label are nonadjacent in $H$. Write $l$ for its cardinality. Then
$$
                  2g(t)\le \sigma+c(Z_0)+c(W)-l .                  \tag{4}
$$
In fact $c(W)-l$ is the **minimum additional payment** for using one position of every label in each of two groups under the single-omission rules of Section 1.

For necessity, a retained point with $m$ users needs at least $m-1$ omissions in each group. A label cannot omit the same point twice, so $2(m-1)\le m$. A retained shared point thus has exactly two users and cannot lie in $B$. Each of its users omits it once. A label can do this for at most two points, which must then be nonadjacent. Deleting points outside $W$ cannot change these counts.

Conversely orient each path or cycle of chosen edges consistently, including cycles of length two. Omit each contact at the tail in the first group and the head in the second. The in- and outdegrees are at most one. The chosen nonadjacency gives valid omissions, and paying for all other shared points gives disjointness in both groups. All other requirements follow from the fixed preliminary cleanup. Apply (2).

Thus even when arbitrarily many labels have common contacts, the price is charged per physical point, with a further saving for contacts that admit opposite assignments. In particular if $B$ and $Z_0$ are empty and the two-user contacts form a disjoint union of paths and cycles with the required nonadjacency, **only** points with three or more users need payment. This exact calculation concerns the two prescribed groups and omission rule. It is not a lower bound on the cost of arbitrary recoveries.

## 4. Nonlinear prices

More generally choose disjoint $I,B\subseteq A$ with $I$ independent and give $i\in I$ any $h_i\ge1$ positions. Assume
$$
 C-|T|\ge |B\cap T|+\sum_{i\in I\cap T}(h_i-1)
                   \quad(T\text{ safe in }H).                     \tag{5}
$$
For a scalar price it suffices to dominate the prefix sums of the decreasing list consisting of the $h_i-1$ and $|B|$ ones, through the length of this list. Set $\sigma=k-|B|-\sum_i(h_i-1)$. This is nonnegative by replacing each $i$ by $h_i$ twins and doubling $B$.

Keep the group tests. At $i$ allow arbitrary omission lists outside $B$ provided for every nonempty subset of $j$ positions there, the original bare neighbours and link edges outside $Z$ missed by all those rows can be hit by at most $h_i-j$ points outside $B$. A bare neighbour is covered by a row containing it, a link edge by a row containing both ends. One sufficient prescription numbers the positions from one and permits at most $l-1$ omissions at position $l$, since the least active index is at most $h_i-j+1$. The opposite single omissions in Section 1 illustrate the extra freedom in the general test.

Then (2) holds with this $\sigma$. Indeed the active positions at $i$ require at most $h_i-j$ drops. Inserting $i$ earns one point plus $h_i-1$ from (5), paying the $j$ sites charged there. The order identity uses $\sum t_j=\sum h_i$. This permits different groupings at every multiplicity. It needs no common high individual deficit.

## 5. A shared neighbourhood at arbitrary width

For $u\ge3$ take $u$ independent labels, two private leaves at each, and $g(u)+1$ independent points adjacent to every label. There are no other edges. At cap $C=2u+g(u)+1$ the leaves and common points form a maximum. Selecting $j>0$ labels allows exactly $2u-j$ points at best. Thus (1) holds for the whole label set at nominal bill $k=u$. Every pair of full rows intersects.

For a single partition of the labels with full rows, any nonsingleton group requires deleting the whole common set. The total surplus of a single partition is at most $g(u)$ by disjoint union of triangle-free graphs. Even allowing one omission at each label, a nonsingleton group can retain at most two common points. For a group of size at least three it can retain at most one, by counting the necessary omissions. In particular a single full-row partition cannot pay.

With the two positions pay the common set once and use two groups of size $u$. The net order gain is $g(u)-1>0$, since $M(3)\ge8$ by the eight-cycle with opposite chords and disjoint union gives $g(u)\ge g(3)$. This tests the shared payment below extremal order. Other reductions are possible on this simple graph.

The outstanding issue is to force profitable groups or affordable cleanup in a genuine first failure. Neither (1) nor (4) alone bounds the cost of making the neighbourhood unions safe. [Checks](two_positions.py) exercise the common selection accounting and the actual site graph. This is a symbolic paper proof.
