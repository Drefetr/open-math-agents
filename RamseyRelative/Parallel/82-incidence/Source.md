# An arbitrary tight family needs four doubles

Use [Matching](Matching.md). We prove a slightly stronger local statement. In **every source block** let $k$ count the degree-two columns and $l$ the degree-two rows, measured in that block. Then $k\ge4$. The columns keep their full multiplicities, so distinct sources make disjoint contributions.

Suppose $k\le3$. The source is nontrivial since all its columns retain at least two incidences. Rows have degree two or three. Counting on the two classes,

$$ l+\sum_{\text{columns }v}(d(v)-3)_+=k. $$

In particular $l\le k$. A block that is a cycle already has $k\ge5$ by centrality. We handle all other blocks.

## 1. Charge mergers before simplifying

As long as there are adjacent degree-two vertices, suppress the path of three edges through such a pair to one edge. This is one merger at either member. It preserves the degrees of all remaining vertices. Mark the new edge with one token plus all tokens of the path. A cycle lies over this path if it uses that edge, paying two extra units of length per token. There are $x\le3$ suppressions, and no parallel pair can yet appear. Its central digon would lift to length at most $2+2x<10$. In particular a degree-two pair always has the required distinct external ends and we still have vertices of degree at least three.

The remaining degree-two centres are independent. Collapse the forests of [Matching §3](Matching.md#3-merging-and-lifting) in both classes, keeping parallel contacts for the moment. The sum of the resulting tree weights on rows is $k-x$, on columns $l-x$. An old token lies either inside one tree or on a surviving contact. The original lift of a central cycle has length

$$ 2a+2\sum d_{\rm tree}+2t, $$

where $2a$ is its present length and $t$ counts the tokens on its actual expanded path. In particular **any** two disjoint central cycles together use at most

$$ B=(k-x)+(l-x)+x=k+l-x\le6-x $$

units of extra half-length. Paths are inside disjoint trees or on separate contacts. Their complementary matchings need not be simultaneous.

If two ports between vertices of weights $p,r$ are parallel, then

$$ p+r+x\ge4,\qquad p,r\le3-x. \tag{1} $$

Both weights are positive. In the proposed $k=l=2$ case any first parallel needs all four mergers, length exactly ten, hence a pentagonal wheel. It does not license a degree drop below three, as the general argument below shows.

## 2. Loss of degree

All repeated pairs form a star if any exist. Two vertex-disjoint pairs would use at least eight units. In a bipartite graph pairwise intersecting edges have a common endpoint.

For three parallel contacts, sum the required four units over their three pairs. Each tree edge separates at most two pairs and each token contributes to at most two. Thus $12\le 2(p+r+x)$, forcing $x=0$, $p=r=3$. No other group is possible, as these use both entire weight budgets. There cannot be five contacts in this group. Over five chosen contacts the ten pairs need 40 units but each of six tree edges supplies at most $2\cdot3=6$. So even here the loss at either end is at most three.

Otherwise all repeated groups are double contacts. At a vertex of weight $p$ every repeated neighbour needs weight at least $4-x-p$, out of a total at most $3-x$. For $p=1$ this allows at most one, for $p=2$ at most two ($x\le1$), and for $p=3$ at most three. Thus simplifying to a single representative always leaves degree at least three, since initially it was at least $3+p$.

We can now invoke the two disjoint short cycles of [Matching §5](Matching.md#5-short-central-cycles-in-braces). Each needs at least two units, so $x\le2$.

## 3. Why Heawood cannot occur

Consider any one of the minimal shore projections in that argument, or the whole uncut brace. Suppose it is Heawood. In the whole case designate any vertex as marker. The four special hexagons of Matching §5 avoid the marker and its neighbours. Hence their vertices had degree exactly three **after simplification but before projection**. A vertex there of positive weight must therefore have lost contacts to a repetition.

* Without repetitions these cycles can use only tokens. There are at most two. One can avoid a specified token by avoiding its vertex or one end of its edge, since there is no common vertex. Thus some cycle uses at most one unit.
* With just one repeated pair, a hexagon avoids both ends. If an end is outside the shore, its possible neighbour inside is incident to the marker and already avoided. If both are inside, use the edge avoidance in Matching §5. This leaves only tokens. For $x=2$, (1) forces weights one and one, and **both** tokens are used by the digon. They are confined to those trees or the contacts between them. For $x\le1$ there was at most one token anyway.
* With at least two repeated pairs choose a hexagon avoiding their common centre (automatic if outside). At most one leaf of this star can lie on it. Two leaves on a hexagon share a neighbour on it, making a square with the centre in Heawood. If the centre is exterior, every interior leaf touches the marker. Each leaf loses only one degree, hence contributes at most one unit when present. For $x=2$ two leaves would exceed the opposite weight budget. For $x=1$ two leaves force centre weight two and both leaf weights one by (1). Both digons must use the single token, so it is inside the centre tree, which the hexagon avoids. For $x=0$ there is no token.

In every case a central hexagon lifts to at most eight, impossible.

## 4. The square count

With Heawood gone, two disjoint central squares are available, one per minimal shore if cut. Consequently $B\ge6$, so $k=l=3$ and $x=0$. All non-centres were cubic. A vertex of weight $w$ has degree $3+w$ before simplifying.

If cut, each of the two disjoint minimal shores has exactly three units of weight. All squares off its marker must use all three units, at full tree distances. A trisum would have two disjoint squares off the marker. In a planar shore there are at least three square faces off the marker. They cannot all contain two specified distinct vertices. In the same class the two have at most two common neighbours, and in opposite classes the square must use their edge, on at most two faces. Thus a single vertex has weight three. Euler gives at least its projected degree in square faces off the marker. Every corner there must work, so it is not adjacent to the marker and has lost nothing in projection. A three-edge tree is a star or a path. In the star no distance reaches three. In the path an internal node has an external port and eccentricity two. Even if that port belongs to a repeated group we can choose it as representative, without changing the simple brace or the faces. It cannot work at either incident corner.

If uncut, a trisum needs nine units. For a planar brace let $s$ be the number of contacts lost in simplification (each loss counts once on each side). On each side the sum of degree excesses over three is $3-s$, so every degree is at most $6-s$. Euler gives $f_4\ge12-2s$. Counting required distances on the faces gives

$$ 3(12-2s)\le 3f_4\le\sum_v w_v d(v)\le6(6-s). $$

All inequalities must be equalities. Thus at every positive vertex all corners must be square corners with full distance for **any** choices of representatives. A tree of weight two or three cannot do this by the same internal-port argument (or its diameter is too small). If all positive weights are one, (1) excludes repetitions, and degree four cannot attain six. This finishes the contradiction.

The argument uses the short-cycle property, not a count of all hexagons in a general cubic graph. In particular four contractions in the two-double test cannot be charged afresh at both ends of a tight cut.

## 5. When central decagons are absent

In fact a source block with **no central decagon needs at least six doubles**. By Matching §2 this applies if its columns contain no five spokes of a pentagonal wheel. Here is the full change to the count. Suppose $k\le5$. All original central cycles now have length at least fourteen, disposing also of the cycle block. In §1, $x\le5$ cannot create a digon, and $B\le10-x$. In §2, disjoint repeated pairs need twelve units so repetitions again form a star. For multiplicity $m\ge2$ between weights $p,r$, sum over all pairs to obtain

$$ 6\binom m2 \le \lfloor m^2/4\rfloor (p+r+x), \qquad p,r\le 5-x. $$

Each tree edge separates a cut of the $m$ ports. Each token inside a tree does the same, and one on a contact contributes to only $m-1$ pairs. In particular $p+r+x\ge6$ and $p,r\ge1$.

* When every repeated group at a vertex of weight $p$ has size two, the loss is at most $(5-x)/(6-x-p)\le p$ since $(p-1)(5-x-p)\ge0$.
* For $m=3,4$ we need $p+r+x\ge9$, hence $p,r\ge4$. There can be only one such group, since all repetitions meet and there is at most one other weight unit on either side. At either endpoint at most one further double contact can occur, giving loss at most four.
* For $m=5,6$ we need $p+r+x\ge10$, so $x=0$ and both weights are five with no other repetitions. Loss is at most five. For $m\ge7$ even $10m^2/4<6\binom m2$.

Thus the simple graph has minimum degree three. The two short cycles need at least eight units together, giving $x\le2$. For a Heawood projection use one of the four hexagons avoiding the star centre, and also the opposite end of the unique group of multiplicity greater than two if present. This is the same edge avoidance as in §3. If there are no repetitions take any of the four. At most one other leaf occurs, of weight at most one if present since it has unchanged simple degree three and lost only one contact. Even with both tokens the hexagon gains at most three units, short of four.

Thus two disjoint squares need ten units and $x=0$, $k=l=5$. In the cut case replace three by five in the minimal shore argument of §4. Every square off the marker must use all five units, forcing one weight-five vertex in the planar case, again impossible by diameter or an internal port. In the whole case a trisum needs fifteen. The planar inequalities become

$$ 5(16-2s)\le 5f_4\le\sum_v w_v d(v)\le10(8-s). $$

Again all must be equal. A tree with at least two edges either has diameter less than its weight or is a path with an internal port. With only weight-one trees no contact can repeat and the degree bound eight is unattainable. This proves the refinement.
