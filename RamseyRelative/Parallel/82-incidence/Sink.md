# Twelve doubles for a closed tight family

Use [Matching](Matching.md). In a closed tight family take any sink block. Every row has all three incidences. Hence the block is nontrivial and each column has degree at least two. Throughout the proof degrees and doubles refer to **this block**. All the triangles are actual host triangles, but there can be further rows outside the block on a column.

We prove the block has at least twelve double columns. Suppose instead that their number $q$ is at most eleven.

## 1. Ordinary rows

Collapse the forest of double columns on triangle rows as in Matching §3. A tree of weight $w$ (number of doubles) gives a row of degree $3+w$ counting all its ports. All remaining columns initially have degree at least three counting multiplicity. The total row weight is $q$.

A repeated column in a row forces distance even and at least four between its ports by the central digon lift. A central square between two tree rows requires

$$ d_1+d_2\ \text{odd and at least three}, \tag{1} $$

where the distances are between the two ports in each tree. Call unaltered tree rows without repetitions **ordinary**. We will also merge some exceptional rows below. Squares on ordinary rows avoiding those mergers still obey (1), since they lift through the later operations unchanged. The same applies to cycles off a cut marker.

Here is the extra restriction from actual triangles. If $d_1+d_2=3$, the lift is a decagon, hence a pentagonal wheel by Matching §2. A specified tree path of length at least two in that lift determines the hub by its first two double columns. At either end triangle it then determines the other spoke there, hence the terminal column. In a simple Pfaffian brace the two terminal columns have at most two common neighbours, so this path can serve **at most one square** there. All applications are to squares avoiding any projection marker and exceptional rows. This uniqueness uses the host, beyond the abstract distance inequalities.

Consequences for ordinary rows in such squares:

* If both weights are at most two, the distances must be two and one. A weight-two row can supply distance two only once in this case.
* With a weight-zero partner, a row of weight three, four or five can support respectively at most **one, two or seven** squares. Distance three uses a three-edge path. The number of such paths in a tree is $\sum_{uv\in E}(d_u-1)(d_v-1)$ by the middle edge. Bounding by all opposite-class pairs gives at most $\lfloor(w-1)^2/4\rfloor$, since the two class sums of $d_v-1$ together total $w-1$. Distance five is possible only for a five-edge path, which has just three paths of length three. Its two leaf triangles have two ports each, giving at most four terminal pairs at distance five, each usable only once by the common-neighbour bound.

In particular **at most one** ordinary square is possible on a collection of ordinary rows of total weight at most three. If there is a weight-three row, its partner has weight zero. Otherwise use the first bullet.

## 2. A projected brace with at most five ordinary units

Consider a minimal tight shore consisting on the row side entirely of ordinary rows of total weight $W\le5$. Alternatively take the whole uncut brace with an exceptional row as marker $b$, all other rows ordinary with $W\le5$. In the projection case $b$ is the exterior marker. We assume the brace has minimum degree three, as ensured below. We show this situation is impossible.

In Heawood the four hexagons of Matching §5 missing the marker and its neighbours have unchanged degree-three rows, hence weight zero. Their lifts are too short. A trisum gives two disjoint squares off the marker, needing six units.

In a planar brace at least three square faces avoid $b$. If all weights are at most two, there are at most two such squares by §1. Otherwise there is a unique row $r$ of weight $w\ge3$, and every square off $b$ needs it since the other rows total at most two. Euler gives at least $d(r)$ such faces. Therefore all corners at $r$ must work, so it misses $b$ and has unchanged degree $3+w$. At most $5-w$ of those faces can have a positive partner, at most one per partner by Pfaffian signs. The second bullet of §1 now gives the contradictions

| $w$ | Required | At most |
|---|---:|---:|
| 3 | 6 | $2+1=3$ |
| 4 | 7 | $1+2=3$ |
| 5 | 8 | $0+7=7$ |

We record a related observation for a whole trisum. An individual summand cannot have only ordinary rows of total weight at most three **outside** its joining square $S$. Its degrees off $S$ are unchanged and its squares disjoint from $S$ survive as squares of the whole brace. A summand itself formed by trisum has at least two disjoint squares off $S$ by Matching §5. A planar summand has at least $1+\sum_{v\notin S}(d(v)-3)$ square faces off $S$. Even one requires three units, so the lower bound is then at least four, contradicting §1. The summand contains $S$, excluding Heawood.

## 3. Repeated contacts and further mergers

After the forest collapses, mark every row with repetitions as exceptional and simplify. As long as a column has degree two, merge it with its two rows and simplify again. Every such column touches an exceptional row, as it originally had at least three incidences and incidences at ordinary rows have not been identified. Declare the merged row exceptional even if repetitions have disappeared. Give it the sum of the weights of its constituent original trees. This accounting ignores the new mergers for weight purposes. It preserves the sum $q$ and the location of all original tree units.

There are at most two exceptional rows, each costing at least four. We call weights four and five **small** here. We need a precise description of a small exceptional row, including at intermediate stages.

### The small exceptional rows

In an original exceptional tree of weight four or five the repeated ports have distance exactly four by parity. They give a wheel with hub $h$, tips $v_0,\ldots,v_4$ in cyclic order, repeated spoke $e=hv_0$, four tree spokes $hv_i$ for $1\le i\le4$, and five distinct rim ports. In weight five the additional triangle is attached at a rim edge. Its new tip is outside the wheel by the induced pentagon and misses $h$ by $K_4$-freeness. Thus it replaces one rim port with two distinct new ports. There are no other repetitions.

If this row absorbs an ordinary tree while remaining small, the merging column must be $e$. Indeed a resulting degree-two column with one ordinary neighbour requires at least two original incidences at this exceptional row. The other tree contains a triangle $hv_0x$ with $x$ outside the wheel and distinct from any extra rim tip, since $x$ sees $h$. In the singleton case this replaces $e$ by $hx,v_0x$, both new.

The only other possibility is an original weight-four wheel absorbing a weight-one tree. Its further triangle attaches along $hx$ or $v_0x$. The edge in that triangle from $x$ to the new tip cannot be a rim edge. In the first case the other new port contains $h$, so also cannot be a rim edge. In the second case a rim coincidence would require the new tip to be $v_1$ or $v_4$, giving a $K_4$ on it and $h,v_0,x$. In either case the two new ports differ from the unused side of $hv_0x$ by distinctness of the two absorbed triangles. Hence after this absorption there is no repetition among surviving columns of this row. No further absorption of an ordinary row is possible while it stays small. Combining two exceptional rows already costs eight.

These arguments only exclude coincidences **between surviving ports**. They require no assertion that the ambient star of a sink double is exhausted inside the sink.

| Original tree | Absorption | Distinct degree | Surviving rim ports |
|---|---|---:|---:|
| 4 | none | 6 | 5 |
| 4 | singleton | 7 | 5 |
| 4 | weight one | 8 | 5 |
| 5 | none | 7 | 4 |
| 5 | singleton | 8 | 4 |

### Termination

The graph immediately after the first collapses has at least two rows. With only one there would be just one remaining column, needing $w+3$ incidences from $w+1$ triangles. It cannot shrink to one pair in the subsequent process. At two rows there are only two columns, yet some row is ordinary or small since $q\le11$. Such a row always has at least three distinct neighbours. Connected matching coverage excludes degree one. Thus at termination all columns have degree at least three, and the only possible vertex of degree two is a single exceptional row of weight at least six. Call such a weight **large**, regardless of degree.

## 4. A shore with one small exceptional row

Let the brace have a marker $b$, one small exceptional row $z$ off it, and at most one unit on all other rows off it. This may again be a projection or a whole brace with another exceptional row designated. All vertices off the marker had degree at least three. A trisum gives a square missing both $b,z$, impossible by (1). In Heawood use a hexagon missing the marker, all its neighbours and $z$, by Matching §5. Its rows are unchanged ordinary singletons.

In the planar case every square off $b$ must meet $z$. As in §2 every corner of $z$ is on a square off $b$, so $z$ has its full degree in the table. At most one corner may have a positive ordinary partner by the common-neighbour bound. Every other corner must have a **singleton triangle** opposite. The two consecutive ports there must be distinct edges of that triangle.

Two rim edges can never work together. Either they are disjoint or a chord would be required. With five rim ports and degree at most eight there are at least $10-8=2$ consecutive rim pairs in the cyclic order, already impossible.

With four rim ports and degree at most eight, one special nonrim port cannot work with **any** rim port. Before absorption it is $e$ (a triangle with a rim edge would repeat a wheel triangle), and after absorption it is $hx$ (disjoint from every rim edge). Let $t$ count rim-rim corners. The number of nonrim-nonrim corners is $t+d(z)-8\le t$ by counting transitions, so at least $\max(0,2-t)$ further corners at the special port fail the singleton test. At least two exceptions are needed in all cases. This proves the claimed exclusion. The same planar argument applies whenever all corners at $z$ must be squares with ordinary partners of which at most one is positive.

## 5. Assembly

If there is a large exceptional row, choose a minimal shore away from it when cut, or designate it as marker otherwise. The rest has at most five units, hence is excluded by §2 or §4. In a projection the vertex opposite the marker rules out a four-vertex brace by its unchanged degree. A whole brace in this case also has a row of degree at least three. This deals with the possible degree-two exceptional vertex.

Otherwise the final simple graph has minimum degree at least three.

* **Cut.** Choose disjoint minimal shores on opposite sides. A shore with no exceptional row needs at least six units by §2. One with one small exceptional row needs at least two more units in addition to that row's four or more by §4. Two exceptional rows already cost eight. Thus $q\ge12$.
* **Whole Heawood.** An exceptional row has degree at least six. Without any such row all weights are zero and a hexagon lifts unchanged.
* **Whole trisum.** If the number of exceptional rows is $i=0,1,2$, at least $3-i$ summands have no exceptional row outside the joining square. Their disjoint outside rows have total weight at most $11-4i$. One summand has at most three ordinary units there, excluded by §2.
* **Whole planar, zero or one exceptional row.** Let $W$ be the total ordinary weight. Every square avoiding the exceptional row needs a corner of distance at least two by (1). An ordinary weight-two row supplies at most three such corners, since both corners at the middle triangle's port fail. Weight zero or one supplies none and weight $w\ge3$ supplies at most $3+w\le2w$. Hence at most $2W$ square faces avoid exceptional rows. The degree excess sums of the two classes coincide. With no exceptional row Euler requires $6+2W$ faces. With one of degree $d$ it requires $6+2(W+d-3)=2W+2d$, of which at most $d$ touch that row.
* **Whole planar, two small exceptional rows.** The remaining weight $W$ is at most three. Euler gives at least $d_1+d_2+W$ square faces, using just the row excesses. For $W=1,2$ no square misses both, and for $W=3$ at most one does by §1. For $W=0$ every corner at either exceptional row must be a square missing the other one, impossible by §4.

This proves $q\ge12$ in each sink. In that sink, positive column excess above three sums to $q$ since every row is complete. On restoring the whole closed tight family these excesses can only increase, and different sinks use disjoint columns. In the family the positive excess again equals the number of original doubles by counting the three incidences per row. This transfers the **sum** of the sink bounds even though individual sink doubles need not remain double.
