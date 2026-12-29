# Order expansion when every marked multiplicity is at least three

**Theorem.** Under the [first-failure hypotheses](README.md), assume every marked edge is in at least three triangles. In every component of the graph of marked edges, ignoring isolates, the average **total** degree in the original host is at least
$$
 9+\frac9{55}.
$$
Every marked vertex of total degree at most nine has at least three marked neighbours of total degree at least ten. Thus this regime is excluded whenever even one marked component fails either test. We do not apply the theorem to a peeled host.

## 1. Returning the centre and several neighbours

Write $d$ for total degree, $d_M$ for marked degree, $L_x$ for the graph induced by the marked neighbours of $x$. This link is triangle-free and has minimum degree at least three. It is nonbipartite by the partial-signing test (sign the spokes alternately if it is bipartite). Consequently $d_M(x)\ge8$. On a shortest odd cycle of length $l\ge5$ every vertex needs an outside neighbour, and any outsider sees at most $\lfloor l/2\rfloor$ cycle points, requiring at least three outsiders.

For $i$ in $L_x$, let $F_i$ be its marked neighbours outside $N[x]$, $B_i$ its bare neighbours there, and put
$$
 c_i=|B_i|+|F_i|-\alpha(G[F_i])=d(i)-1-m(xi)-\alpha(G[F_i]).
$$
All contacts inside $N[x]$ are marked. The graph on $F_i$ is triangle-free. There are at least three points in $F_i$. Indeed in $L_i$ the neighbours of $x$ form an independent set and each needs at least two further neighbours. If only two are available the link is bipartite. Hence
$$
 c_i\le d(i)-6.
$$

For independent $I\subseteq L_x$ and independent $J$ in $L_x$ disjoint from and anticomplete to $I$, delete $N[x]\setminus J$ and, for each $i\in I$, a set $D_i$ consisting of $B_i$ and a minimum vertex cover on $F_i$. The residual intrinsic safe sets can all take $x$ and $I$ in $G$. No bare conflict remains, no triangle through $x$ can occur, and each $i$ has only independent retained contacts. Therefore
$$
 d(x)+1-|J|+\left|\bigcup_{i\in I}D_i\right|
 \ \ge\ 1+M(C)-M(C-1-|I|). \tag{1}
$$
This uses smaller-cap comparison on the induced remainder only. For $|I|=1,2,3$ the right sides are at least $9,14,19$ by the [recorded inputs](README.md). In particular, if the left side with **sum** of the $c_i$ equals the lower bound, every choice of the minimum covers must be pairwise disjoint.

Call a marked vertex low at $d=8$, light at $d\le9$, heavy at $d\ge10$, and strong at $d\ge11$. Low vertices are light and strong vertices are heavy.

**Overlap rule.** Suppose three neighbours $j,k,l$ of $i$ in $L_x$ have $|F_i|\le5$ and
$$
 d(x)+1+c_j+c_k+c_l\le19.
$$
If each of $F_j,F_k,F_l$ has independence two and at least four points, this is impossible. The three labels are independent. Each has at least two common exterior contacts with $i$, since the corresponding edge has at least three tips and only $x$ is inside $N[x]$ by $K_4$-freeness. Two of the three lists in $F_i$ overlap. At either participating label we may include the common point in a minimum cover, by retaining a nonadjacent pair on the other at least three points. This contradicts (1).

We frequently use this when a sum was estimated by replacing $c_j$ by $d(j)-6$. At equality in that estimate $m(xj)=3$ and $\alpha(G[F_j])=2$, so $|F_j|=d_M(j)-4\ge4$.

## 2. The light vertices

If $d(x)=9$ and a light $i$ in $L_x$ has three light neighbours in that link, their three costs are at most three each. By (1) equality is compulsory throughout, contradicting the overlap rule since $|F_i|\le5$. Thus the light part of $L_x$ has maximum degree two. Every light point sees a heavy one there. A single heavy point would give a bipartite link. For two adjacent heavy points their independent open neighbourhoods cover the link, also impossible. For two nonadjacent ones a light point seeing both could see no light point and have degree only two. Hence each light sees just one, and the two independent neighbourhoods with the opposite heavy points added again bipartition the link. Zero heavy points contradicts minimum degree three.

If $d(x)=8$, three independent light labels would give cost at most $9+9=18$ in (1). Thus there are at most five light points (any six have a triangle or independent triple, by considering three neighbours or three non-neighbours of a point). Again there are at least three heavy points.

For a low $x$ having a low neighbour $i$ we have $m(xi)=3$. Otherwise $c_i\le1$ and at least three non-neighbours of $i$ remain in $L_x$ off $i$, by the argument for $F_i$ with roles exchanged. Retain a nonadjacent pair of these as $J$ to obtain cost at most eight. Moreover **all four** non-neighbours of $i$ in $L_x$ are heavy. For a light one $j$, costs at most two and three give total at most fourteen. Equality forces both multiplicities three and no point off their two closed link neighbourhoods. These two sets of size four would partition the link. Swapping the two centres between the classes of their neighbours gives a bipartition. Thus the low neighbours of a low vertex form a clique and there are at most two. The low vertices induce disjoint cliques of sizes one to three.

## 3. Counting heavy neighbours with weights

For a heavy $y$ put $t_y=\alpha(L_y[\text{low}])$. Here and below the empty graph has independence zero. If $t_y\ge3$, take three labels from that independent set and keep the other $t_y-3$ as $J$. By (1),
$$
 19\le d(y)+1-(t_y-3)+6,\qquad t_y\le\max(2,d(y)-9)
$$
with the second inequality valid also when $t_y<3$. Give weight $w_y=1$ at degree ten and $2$ at strong vertices. The low part of $L_y$ consists of isolates and single edges. Distribute $w_y t_y$ by giving each isolate $w_y$ and each endpoint of an edge $w_y/2$.

**Each low $x$ receives at least five.** We give the details of the tight case. At this centre the costs of three independent labels summing to at most ten force equality by (1). In particular if their degree bounds sum to ten, the overlap rule applies whenever they are neighbours of one link point with at most five marked exterior contacts.

* Suppose $x$ has no low mate. If exactly three neighbours are heavy, the five lights form a pentagon. Indeed they have no independent triple and no triangle, forcing every degree there to be two. Every heavy point sees some light in $L_x$ by minimum degree three. If it has degree ten, use it and the two light neighbours of that light point. The cost bounds are $4,3,3$, impossible by overlap. Hence all three are strong. With at least five heavy contacts, or four and at least one strong, the claim follows directly.
* Still with no low mate, suppose there is no strong contact and exactly four heavy contacts. At a light point of the link, two light neighbours together with any third neighbour would violate (1) or the overlap rule (bounds $3,3,4$). Thus the four lights have maximum degree one among themselves. Having no independent triple, they induce two disjoint edges. Each light must see at least two heavies and each heavy sees at most one end of each light edge, so each heavy sees exactly two lights. At every heavy its two light neighbours and a third neighbour again give the bounds $3,3,4$. Thus each heavy must have at least six exterior marked contacts to evade overlap. These contain an independent triple, so each heavy has cost at most three. Now every label costs at most three, impossible by (1) on the three neighbours of any link point.
* If $x$ has exactly one low mate $i$, the four points outside $N_{L_x}[i]$ are heavy and pay full weight. If there were no strong point, at every neighbour $j$ of $i$ in the link take $i$ and two other neighbours of $j$. The bounds $2,4,4$ force $|F_j|\ge6$ to evade overlap. Hence these three neighbours of $i$ all cost at most three, impossible by (1). A strong among them pays at least one more unit, and a strong among the four outside gives the extra unit itself.
* With two low mates they see each other in $L_x$, so all six others are heavy. Four see one mate, and two see neither, since the mates have link degree three and cannot have a common neighbour. The basic payment is four. At either mate its three link neighbours include the other mate of cost at most two. If both remaining neighbours had degree ten the bounds $2,4,4$ would contradict overlap. Thus each pair has a strong point, giving another half unit each.

## 4. Summation within one marked component

Let $N$ be its order, $L$ its low count, $K$ its heavy count and $D=\sum_{y\ {\rm heavy}}(d(y)-9)$. We have
$$
 5L\le\sum_y w_y t_y\le 2D
$$
by §3, summing over heavies. Each heavy $y$ has at most $10(d(y)-9)-w_y t_y$ light marked neighbours. For $d(y)\ge11$ this bounds even its full degree. For degree ten we check that at least $t_y$ slots are unavailable.

If a heavy $y$ sees a low $x$ by a marked edge, then $y$ has a heavy neighbour in $L_x$. Otherwise any three of its neighbours in that link give an independent light triple, impossible. This settles $t_y=1$, and also $t_y=2$ if $d_M(y)<10$. When $t_y=2$ and $d_M(y)=10$, take two nonadjacent low neighbours $x,i$ in $L_y$. They have disjoint open neighbourhoods there. Indeed if both multiplicities are three and they overlap, at least three link points remain off their closed neighbourhoods. Keeping an independent pair gives cost at most $11-2+2+2=13$ in (1). If one multiplicity is four, its cost is at most one, and with the other multiplicity three at least one point remains to keep, again giving at most thirteen. Two fours are already impossible by cost. Higher multiplicity at a low endpoint is impossible by the three exterior marked contacts. Thus the required heavy neighbours for $x,i$ are distinct. This proves the slot bound.

Every light vertex has at least three heavy contacts by §2. Consequently
$$
 3(N-K)\le10D-5L,\qquad
 N\le(13D-5L)/3\le(55/9)(D-L),
$$
using $K\le D$ and $5L\le2D$. The sum of total degrees is $9N+D-L$, as claimed.
