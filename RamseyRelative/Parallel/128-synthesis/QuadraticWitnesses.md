# Quadratic witnesses and disjoint return obstructions

**Theorem.** For optional returns in [Exchange witnesses](ExchangeWitnesses.md), the worst local witness size grows quadratically in its transversal number $t$. The lower bound already occurs for a single deleted marked pivot, inside one genuine intrinsic maximum. This differs from the linear bound for compulsory returns. At first-failure order the upper bound forces disjoint obstructions inside one selection, and gives a second packing bound under reoptimisation after deletions. The example fails the latter test.

## 1. A critical subfamily

A safe selection in a four-clique-free graph avoids bare edges and triangles. Write $\tau$ for minimum hitting size. Suppose $L$ is an independent set of labels and $S$ is disjoint and safe, with all conflicts frozen in the original graph. Every conflict in their union uses one label and one or two points of $S$. If their transversal number is at least $t\ge1$, take a minimal subfamily still of transversal number at least $t$. It has number exactly $t$, dropping by one on removal of any edge, since one point pays for that edge.

Write $U(t)=2t^2+t$. The subfamily uses at most $U(t)$ points **including labels**. Indeed pad each pair with its own new point. For every subfamily a cover using a new point can replace it by an original endpoint without increasing size, so criticality and transversal number persist. Apply the order bound of [Gyarfas, Lehel and Tuza (1982)](https://doi.org/10.1016/0095-8956(82)90065-X) to this 3-uniform critical hypergraph on its incident vertices. The explicit bound is also recorded in [Kezdy and Lehel, section 5](https://arxiv.org/pdf/2204.02859#page=5), which gives the sharper asymptotic $\binom{t+2}{2}+O(t^{5/3})$ for the maximum order. We use the elementary numerical bound $U(t)$ throughout.

At least $t$ original labels and at least $t$ original exterior points occur, as either side covers the family. Every projection choosing one exterior point per conflict has a matching of size at least $t$, by bipartite cover duality. The subfamily and its two vertex sets work simultaneously for every projection.

For an inclusion-minimal optional witness $W$ of the preceding paper, $t=b+p-r+1$, where $b$ counts active old labels, $p$ is the number of possible returns and $r$ is the site count selected. Every $w\in W$ occurs in the subfamily since deleting it lowers the optional price. Hence
$$
                        |W|\le U(t)-t=2t^2.                       \tag{1}
$$
This improves the cubic estimate there. Labels omitted by the critical subfamily need not preserve the old activation count. We only use the subfamily directly for its transversal and projection properties.

## 2. Two packing statements at Ramsey order

Use one least failure $G$ at order $M(C)+1$, the [smaller-cap comparison](StructuralGuide.md) and $\Delta_d=M(C)-M(C-d)$. Fix an independent pool $P$ of order $p$ and integers $1\le d\le p$, $1\le t\le p-d+1$. A block means a critical subfamily as in section 1 with price $t$.

**Within one selection.** For any safe $T$ outside $P$ of size at least $C-d+1$, the conflicts on $P\cup T$ have transversal number at least $p-d+1$, since their complement after covering is safe. Thus inside this one union there are at least
$$
              \left\lceil\frac{p-d+2-t}{U(t)}\right\rceil            \tag{2}
$$
vertex-disjoint blocks. Indeed take a maximal disjoint collection. Removing its vertices leaves transversal number at most $t-1$, and each removed vertex costs at most one unit. In particular every projection has simultaneous matchings of size $t$ in each block, using different labels and different exterior vertices. This also applies to any single near-maximum delivered by a site construction. For the full union alone, direct matching already gives $p-d+1$. The additional assertion is localisation on disjoint bounded sets fixed before projection.

**Under reoptimisation.** Suppose $p\le\Delta_d$. Keep $P$ fixed and consider the exterior supports of blocks lying in $P\cup T$ for some intrinsic $(C-d+1)$-set $T$ of $G-P$. A common transversal outside $P$ must cost at least
$$
                              \Delta_d-p+1.                       \tag{3}
$$
In fact after deleting any $Y$ outside $P$ of size at most $\Delta_d-p$, the order left after also deleting $P$ exceeds $M(C-d)$. It supplies a fresh intrinsic selection in $G-(P\cup Y)$, still safe in $G-P$ and in $G$. Apply (2). This argument recomputes intrinsic safety after each deletion, including the loss of supporting tips. Taking a maximal exterior-disjoint collection gives at least
$$
              \left\lceil\frac{\Delta_d-p+1}{U(t)-t}\right\rceil       \tag{4}
$$
blocks disjoint on the exterior. These may reuse labels and may belong to different selections. Conversely (2) has no such reuse. Whenever $p\le\Delta_d$, (2) is guaranteed on at least one selection.

A mixed version chooses blocks with both sides disjoint while reoptimising. Initially delete $P$ and at each step additionally delete the exterior points used so far. Use only labels not yet spent. As long as at most $\Delta_d-p$ exterior points and at most $p-d+1-t$ labels are spent, another block exists. Each step uses at most $U(t)-t$ points of either kind. No pivot or witness from a different graph is identified with one here.

### Spending surplus to shrink the blocks

There is a stronger bound whenever the guaranteed transversal number $a=p-d+1$ exceeds the target $t$. Put
$$
 k=\min\{t,\lfloor(a-t)/2\rfloor\},\qquad
 D=2k+2(t-k)^2.
$$
In (4) one can replace the denominator by $D$. Indeed take $k$ disjoint individual conflicts successively, removing their vertices. The remaining transversal number is at least $a-3k\ge t-k$, and before each required step it is positive. Append a critical family of price $t-k$ on the remainder, empty if $k=t$. The union is itself critical, since its parts are vertex-disjoint. It uses at most $D$ exterior vertices, and the same bound holds for labels. This works afresh after every affordable deletion. In particular for $a\ge3t-2$ the exterior cost is at most $2t$.

Inside one selection (2) strengthens to
$$
                     1+\left\lfloor\frac{a-t}{3t}\right\rfloor .
$$
While at least $4t$ units remain, take a block of $t$ disjoint conflicts at cost at most $3t$ vertices. Repeat for the indicated number of preliminary blocks and extract a final critical block at the remaining price of at least $t$. This separates the cost of the final tight block from the linear cost of each earlier one. In the mixed procedure one may recompute $a$ from the remaining labels at each step and use the corresponding $D$.

## 3. A selector with a single unit of slack

We give a construction to test whether (1) can be made linear by the special form of graph conflicts. Let $n\ge2$. Make $n$ cells in a row. Cell $i$ is a clique on a distinguished point $y_i$, a left port if $i>1$, and a right port if $i<n$. Join the right port of each cell to the next left port. Replace the edge between the ports in every interior cell by a path of length three with two new internal points. Call the triangle-free graph $Y$.

It has $5n-6$ vertices, independence number $2n-2$, and cover number $c_Y=3n-4$. Forbidding every distinguished point drops independence by one. One may reach full independence using exactly any prescribed single $y_j$ among them. Before subdivision the upper bound is one per cell. Choose the right ports before $j$ and the left ports after $j$. Adjacent choices of the same type never clash, and the middle point has no external edge. Without distinguished points the $n-1$ joining edges partition the ports and all right ports work. Subdividing an edge twice adds exactly one to independence, also with any distinguished points forbidden. An old independent selection extends by one new point, and a selection taking both old ends uses neither new point and can discard one old end. The substituted ends are ports.

Take a disjoint copy of $Y$ and add a leaf $z_i$ at each of its distinguished points, calling the result $X$. Its cover number is $c_X=3n-3$. Requiring $k$ specified leaves in the cover raises this by exactly $(k-1)_+$. Indeed if all distinguished points are avoided in the independent set one takes $2n-3$ old points and $n-k$ leaves. If $k>0$ one can take $2n-2$ old points with a sole distinguished point at a forbidden leaf and keep $n-k$ leaves. For $k=0$ using a distinguished point costs at least one leaf.

## 4. A quadratic array of compulsory exterior points

Use independent labels $a_1,\ldots,a_n$, $c_X$ further labels joined to all of $X$, and $c_Y$ further labels joined to all of $Y$. Keep these groups separate. Add a bare edge $a_i z_i$ and join $a_i$ to every $y_j$ of $Y$. Add a private point $w_{ij}$ adjacent just to $a_i,y_j$ for every ordered pair. There are no other edges. The graph is four-clique-free. On the exterior
$$
                      E=V(X)\cup V(Y)\cup\{w_{ij}\}
$$
every edge has label support and no triangle occurs. The only conflicts are the singleton records at $z_i$, the triangles on internal edges with the corresponding full group of labels, and $a_i y_j w_{ij}$.

The transversal number equals the label count
$$
                         b=n+c_X+c_Y=7n-7.
$$
All labels cover. For the reverse bound suppose $k$ of the $a_i$ are omitted from a cover. This forces the corresponding $k$ leaves into the cover. The $X$ part including its full group costs at least $c_X+(k-1)_+$, since either all its labels are taken or the internal graph must be covered. The $Y$ part costs at least $c_Y$. If $k>0$, either some array point must be taken or every $y_j$ must be taken. The latter also costs at least one extra in the $Y$ part, by section 3 (and immediately if all its labels are taken). Together with the $n-k$ selected labels this gives $b$.

Deleting **any one** $w_{ij}$ lowers the price to $b-1$. Omit $a_i$ alone among the first labels, cover $X$ optimally with $z_i$, and cover $Y$ optimally leaving just $y_j$ uncovered among its distinguished points. This covers all remaining conflicts. The drop cannot exceed one.

## 5. One marked pivot and one actual maximum

Call all $b$ labels old requests $A$. Introduce a pivot $v$ and a point $h$ joined to $v$ and all of $A$, with no further contacts at $h$. Give $v$ a separate diamond by adding $l,d,e$ with edges $vd,ve,ld,le,de$. Now $v$ is marked and $A\cup\{v\}$ is independent. In $G-v$ take
$$
                         T=E\cup\{h,l,d\}.
$$
It is intrinsically safe, and both $G$ and $G-v$ have rank $|E|+3$. Indeed the old array part has rank $|E|$ by section 4. At most two of $l,d,e$ can be used and at most one of $v,h$.

Use the optional test on subsets of this $T$, with $P=\{v\}$ and $r=1$. Without $h$ the pivot is inactive, so no witness is possible. With $h$ all old labels are active. The edge $vh$ requires one deletion disjoint from the array part, and deleting $h$ suffices to handle all new conflicts in the test. Thus the full set has price $t=b+1=7n-6$. Omitting even one array point drops the price below $t$, by section 4. Every witness inside this maximum therefore contains **all $n^2$ array points**. Together with (1) this gives quadratic worst-case growth for these local witnesses. The constant is not claimed optimal.

For intermediate prices add $0\le s<7$ further old labels, each joined only to $h$ and its own new exterior leaf. Include these leaves in $E$ and $T$. The extra disjoint bare pairs increase the array cover number by $s$, every original grid drop persists, and the rank calculation holds with the enlarged $E$. Thus at every $t\ge8$ the worst minimal witness size is at least $\lfloor(t+6)/7\rfloor^2+1$, counting $h$ too.

This family cannot be a first failure. Each $w_{ij}$ has degree two, so deleting its closed neighbourhood permits it to return at cost three, within $\Delta_1$ by the [positive-cap merge](AdjacentClasses.md#1-choosing-the-pairs). Also the independent row $\{h\}$ hits every intrinsic maximum after the pivot deletion, since without $h$ a selection there has size at most $|E|+2$. In fact (3) fails for $P=\{v\}$ and $d=t=1$. Every conflict involving $v$ meets $\{h,d\}$, so the exterior price is at most two, below $\Delta_1$.

[Checks](quadratic_witnesses.py) test the selectors, actual graph conflicts and the cover drop at each array position. What remains is to force a failure of the simultaneous packing or of the stronger deletion-resilient condition in an actual first failure.
