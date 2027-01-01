# Combining overlapping rows with an independent choice of template

Two different recovery tests on one opening can be added. The
price of doing so is a **single reserve** for the independence
number of the template, irrespective of how its contacts overlap
the other rows. A template found anywhere on the opening then
strengthens the joint avoidance bound on every expensive pair.

On a connected family at cap $5t$, arbitrary mutually nonadjacent
sites recover at most $4t$ vertices, as do complete bipartite sites
using one row per shore. A pentagon template by itself recovers
$5t$. Combining it with an extra row recovers $6t$ (Section 4).

## 1. The reserve rule

Let $K$ be four-clique-free with intrinsic safe rank at most $c$.
Safety excludes bare edges and triangles. As in
[JointAvoidance](JointAvoidance.md) write
$$
 f(U)=c-\max\{|T|:T\text{ safe in }K,\ T\cap U=\varnothing\}.
$$
All tips in $K$ still count. A row is an independent subset of
$K$. A site on that row sees precisely its members in $K$.

Use a triangle-free template $Q$ on $m$ new sites with independence
number at most $r$. Give its sites rows disjoint across every
template edge. Suppose this installation by itself has cap at most
$c$. Equivalently,
$$
 f\left(\bigcup_{v\in S}R_v\right)\ge |S|
                  \quad(S\text{ independent in }Q).
$$
In particular, it suffices that each $f(R_v)\ge r$. All new edges
are bare by the independence and disjointness conditions.

Choose any additional list of rows $I_i$ with positive integral
multiplicities $w_i$. These sites have no edges to each other
or to the template. They may use **the very same contacts in $K$**
as the template. For each nonempty subset $J$ of types require
$$
               w(J)+r\le f\left(\bigcup_{i\in J}I_i\right),
               \qquad w(J)=\sum_{i\in J}w_i.                     \tag{1}
$$
Then all $m+\sum_i w_i$ sites fit at cap $c$.

Indeed there is no new triangle. If no additional site is taken,
use the template test. Otherwise the old selection avoids all
represented additional rows. Its deficit pays for all their copies
and up to $r$ template sites at once, by (1). This proof does not
require that the two constructions have the same worst selection.
Only the rank function on the common graph must agree.

## 2. A price for every pair on that graph

Let $h$ be an upper bound on how many sites of this form can be
installed. The main applications are:

* At the least failure, a join of cap $c=C-d$ with $d>0$ gives
  $h=M(c)-|K|$ by smaller-cap comparison. In the notation of
  [EnforcementPrice](EnforcementPrice.md) this is
  $|Y|+|Z|-b_d$.
* At $c=C$ one can use $h=L(C)-|K|$. Subtract another one if the
  host of maximum order minimizes marks and $K$ has already reduced
  their number. This applies in particular after deleting any set
  touching a mark. Template edges as well as site contacts are bare.

Write $a=f(I), b=f(J), g=f(I\cup J)$ for **any** two rows.
If $a,b\ge r$, then
$$
                  m+\min(g-r,a+b-2r)\le h .                       \tag{2}
$$
Indeed take up to $a-r$ and $b-r$ additional sites of the two
types, with total at most $g-r$. Fill one then the other. This
attains the displayed number and respects (1), including when
one multiplicity is zero. A single row of price $a\ge r$ similarly
gives $m+a-r\le h$.

In particular consider any successful template with $m\ge2r$.
Then every row has price at most $h-m+r$, since $h\ge m$.
It follows that
$$
       a+b>h-m+2r\quad\Longrightarrow\quad g\le h-m+r .            \tag{3}
$$
In fact the hypothesis now forces both prices above $r$, and
(2) gives the result. Thus the pair must share a safe avoiding
selection of size at least $c-h+m-r$. The template may depend
on neither row, either row or both, and one template enforces
(3) for all pairs. In particular if $m=2r$ the original trigger
$a+b>h$ buys **$r$ more points** than the unassisted joint test.

### Finding a template

For disjoint rows $U,V$ take $r=\min(f(U),f(V))$ and the complete
bipartite template with $r$ sites per shore. Thus one may use
the maximum such $r$ in the preceding conclusion. More generally
if $M(r)$ disjoint rows each have price at least $r$, put a
triangle-free Ramsey extremizer on them, giving $m=M(r)$.
Pairwise disjointness need only hold across the chosen template
edges. The same test works with a smaller template or with the
exact union inequalities of Section 1.

There is also a test entirely inside the original pair. Suppose
$a+b>h$ and set $r=h+1-g$. The independent-site bound gives
$g\le h$ and $1\le r\le\min(a,b)$. Two disjoint rows of price
at least $r$ contradict (3). Hence
$$
                     |I\cap J|\ge a+b-2r+1.                     \tag{4}
$$
Otherwise allocate the intersection to the two sides, removing
at most $a-r$ points from $I$ and $b-r$ from $J$. Removing a
point from a row lowers its price by at most one, since one can
discard that point from any avoiding selection. The two resulting
disjoint rows give the contradiction.

## 3. Actual traces at the intersection threshold

Put $X=I\cap J$. For each safe $T$ of size $c-r+1$ missing $I-J$,
record $T\cap X$ on the first list. Do the symmetric operation
on the second list. The first traces have size at least
$u=a-r+1$, the second at least $v=b-r+1$, by dropping the trace.

Every red-blue colouring of $X$ must contain an all-blue first
trace or an all-red second trace. Otherwise retain the red points
in $I$ and the blue ones in $J$, together with their respective
private parts. Both disjoint rows have price at least $r$.
This test allows both lists to use the same trace. For example
with red probability $z$ on each point, a necessary condition is
$$
          \sum_{S\text{ first}}(1-z)^{|S|}
           +\sum_{S\text{ second}} z^{|S|}\ge1\quad(0\le z\le1),
$$
counting distinct traces within each list.

At equality in (4), $|X|=u+v-1$. Colour any $u$ points blue
and the rest red. The second list cannot fire, so precisely
that blue set is a first trace. Interchanging sides shows that
**all** $v$-subsets are second traces. Removing each first trace
from its witness leaves an avoiding maximum for $I$ of size
$c-a$ which admits all those $u$ points simultaneously. It
might admit more. All statements refer to actual selections
of the one residual graph.

## 4. Strict gain on one graph at every scale

Take the triangle-free graph on digits 0 through 7 with edges

    07 03 12 14 23 25 34 47 45 46

Replace every vertex by $t\ge1$ independent points with complete
contacts over edges. Write digit strings for unions of whole
fibres. The maximal independent sets of the base are
$$
                    024,\quad0156,\quad13567,\quad026,\quad267.
$$
Indeed through 4 only 0 and 2 are available. Without 4, taking
0 leaves a choice between 2 and the pair 15, with 6 available.
Without 4 or 0 the two maximal choices come from taking 2 or
taking 15. Projection now gives $c=5t$ with unique top $13567$.

**Independent sites.** Any usable row must hit that top, so
cannot contain any point of 4. Thus all independent sites can
accompany the entire fibre 4, bounding their number by $4t$.
Put $I=0156$, $J=267$. The table gives
$$
                     a=3t,\quad b=2t,\quad g=4t.
$$
So $4t$ is attained by the joint price. In particular every
choice of arbitrarily many independent rows is covered by the
upper bound, including rows cutting through fibres.

**Two disjoint rows.** For any disjoint $R,S$ one has
$f(R)+f(S)\le4t$. Only a row $R$ with price above $2t$ needs
consideration. It must project inside $0156$, since each other
maximal row has price at most $2t$. Let $P=156$. The top gives
$f(R)\le |R\cap P|$. If $S$ uses 0, it too has price at most
$|S\cap P|$ by the top. Otherwise $0156$ gives
$f(S)\le t+|S\cap P|$. Disjointness proves the bound. It is
attained by $15$ and $36$, of price $2t$ each. Thus $4t$ is
also the exact maximum for a complete bipartite graph using one
common independent row per shore with bare contacts and edges.

**Combining both rows with one bipartite template.** Take $t$
sites on each of $15,36$ with complete contacts across. Now
$m=2t,r=t$. Keep $2t$ more sites on $I$ and $t$ more on $J$,
all outside the template. These meet (1) with equality for each
singleton and the pair, giving $5t$ new sites. With this template
the single-row reserve rule alone yields at most $4t$ since no
row has price above $3t$.

**Larger template.** Use the cyclic list of rows
$$
                        13,\quad56,\quad17,\quad35,\quad67.
$$
Each has price $2t$ by the table, and consecutive rows are
disjoint including at wraparound. Use $t$ sites per row with
complete contacts between consecutive groups. This pentagon
blow-up has $m=5t$, $r=2t$. Add a further $t$ independent sites
on $I$, using $a-r=t$. The result has $6t$ new sites at the same
cap. Equivalently (2) gives $5t+\min(2t,t)=6t$.
The pentagon trade here is explicit. We make no optimality claim
over arbitrary templates with other contacts.

These are below-order controls. Equations (2)–(4) constrain
a genuine first failure but do not force the required rows
on every graph. [Checks](reserved_sites.py) recompute the ranks,
test the mixed construction and verify the base table.
