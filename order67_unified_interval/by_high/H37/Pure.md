# Excluding the eight unmixed records

After the [individual floor](Floor30.md) and [mixed case](Mixed.md),
every low is active and every high is pure. The [transfer table](Transfer.csv)
leaves eight such records and 48 record/X pairs. Identify points only by
$(e,D,X)$, retaining all bits in each mask. This gives 38 distinct points.
All the arguments below work for every union excess at the same point.
In particular the 133 induced edges can include an edge outside the
individual witness. We use equality with the witness only at $e=D=24$.

Use [Stars](Stars.md) with its closure rows, including the corrected
two-continuation allowance in [Contact](Contact.md). Here $C=A$ has 30
vertices, $Y$ has 37, and deleting any low suffices. Write $b,h,R$ for
bare, marked and internal bare degrees on $C$, $L$ for the number of
edges of the marked link, $t=b-R$, and $B=\sum_C R/2$. Initially
$2B\le56-e\le32$ by coverage. With $u=D-e$ the positive width is
$V=540-2D+e$. Bound the full width above by $V+666+2X$, rounded down
to $e$ modulo four. Use the largest of each of these caps in a group,
always keeping the individual right sides.

## Prices for all the pure deletions

For every pure centre of degree $d$ with $p$ positive neighbours put
$F=N(y)$. Require the [new comparison bounds](Add.md) per type at
$d\ge10$. Use the same comparisons summed across **all** pure centres,
including the [simpler tangent](../H36/README.md#summing-closed-neighbourhood-tests-by-class)
at smaller degrees. The scale $s$ is 1000 and the five values of $\beta$
are 0, 100, 150, 200 and 250. Write $Q_y$ for the lower bound on
$sW'+2\beta W'_C$ in Add, allowing an additional deletion when $p=0$.
Write $\rho$ for the total number of marked triangles less the marked
edge count. As in [Stars](Stars.md#a-common-omission-estimate-including-mixed-highs),
with $p>0$ we can omit at least
$(\sum_{F\cap C}(L-h)-\rho)/5$ marked edges across the two comparisons.
All such edges have both endpoints in $C$, so each costs two units
of each width. The comparisons after omissions still satisfy Add.
If $p=0$ the numerator is nonpositive by rank. Hence

$$
15(sW'+2\beta W'_C-Q_y)
+6(s+2\beta)\left(\rho-\sum_{F\cap C}(L-h)\right)\ge0.
$$

Summing gives the row called all. In particular $6\rho=\sum_C(2L-3h)$
and each low is charged on exactly $t$ pure neighbourhoods. This uses
the actual widths on the same host throughout.

## Private groups

Order the $p$ positive anchors in $F$. A positive outsider missing every
pure anchor must see a positive one by diameter. Assign it to the last
one it sees. The class assigned to anchor $i$, indexed from one, is
safe inside that anchor's neighbourhood. It misses every pure and later
anchor, so it has at most $13-d+i$ members. Thus at most
$P=p(27-2d+p)/2$ outsiders miss all pure anchors. This proves the miss
row by requiring at least $30-p-P$ hits from pure anchors into $C$.

For $d=11,12$ use the [private options](Stars.py) of Stars. In particular
$z$ zeros have no bare contact with $F$ and $j$ singles have their only
bare contact at a positive anchor. Both classes miss all pure anchors,
so $z+j\le P$. A zero with a unique marked contact can use only a
positive anchor. At most $14-d$ such users per anchor can coexist since
they form a safe set with all other anchors. Thus the zeros cost at least
$Z=z+(z-(14-d)p)_+$ marked hits.

Write $J=\sum_{F\cap C}R$ and $M_F=\sum_{F\cap C}h$. Of the $B$ bare
edges in $C$, the $J$ touching anchors cannot buy conflicts among
users. In particular $J\ge j$. The cost of zero versus group
conflicts is at most $B-J+(13-d)(M_F-Z)$, by the same independent
shared users as in Stars. This tightens the zk row. Also enforce this
test on each option alone using $J\ge j$ and $M_F\le12p$ since every
anchor sees the pure centre. Test total conflict demand against
$B-j+37p$, reduced to $B-j+31p$ in the special case below. All tests
are preserved by the original dominance reduction, which keeps $z$
fixed while only weakening demands on conflicts, $j$ and double groups.

## The saturated case at 132 edges

Here $e=D=24$. All lows have degree thirteen and all 132 marked edges
belong to a single minimal witness by the floor. Thus every marked
link is connected, with minimum degree two and at least two uncut
edges in every bipartition. The maximum marked degree is twelve
by [Thirteen30](Thirteen30.md). Use link edge ceilings 12,16,20,26,31
at marked degrees eight through twelve respectively from the
[eight and nine seeds](../../critical_transfer/round3/Seeds.py) and
[large-link bounds](../../simultaneous_selection/transition/No13.md).
Impose them on both vertex and incidence totals, keeping the original
interpolation of Stars.

### Internal degrees

Let $w$ be the sum of marked-neighbour excesses $h(v)-8$ at a low.
The doubled contact bound is 186. Marked middles supply at most 17
less their excess, bare low middles at most eight, and pure middles
at most 24. This gives

$$
w+2L\le17h+8R+24t-186.
$$

Here $L\ge h+1$ since equality with $h$ would give a single cycle,
contrary to the bipartition constraint. Use the [prescription test](Floor30.md)
at any link position. The prescribed set has size at most nine, and a
remaining failure needs 65 edges. If the centre and its whole link
disappear they cost $8h+w-L$ edges, which must be at most 67.

* At $h+R=13$ the upper bound is $9h-82$, forcing $h=12,L=13,w=0$.
  When all positions are light, starting at any one removes them all
  by connectivity and minimum surviving degree eight. The centre
  disappears too. This costs 83 edges.
* At $h+R=12$ the upper bound is $9h-66$, so $h\ge10$. At ten we
  have $L\le12,w\le2$. If there are heavy positions, at most two
  occur. Each component of lights touches one, so some heavy touches
  components totalling at least four lights. Start there. The centre
  loses at least five positions and disappears. All remaining lights
  follow it, and the possible other heavy loses the centre and all
  its link neighbours. This costs at least $80-12=68$. The all-light
  argument gives the same contradiction if there is no heavy.
  At eleven or twelve the all-light loss would be at least 72.
  Thus $h\ge11$ and $w\ge1$, justifying one further unit in local.

### Counting repeated zeros

Take $d=12$ and a zero $x$. Let $k$ be the option's lower bound on
the number of distinct anchors with two singles. Put $n=z+k$ and
suppose $n\ge10$. Choose one conflict of $x$ with each of the other
zeros and one with each of $k$ doubles. These give $n-1$ different
positive neighbours outside $F$. The $q$ contacts of $x$ in $F$ are
marked, with $q\ge1$. If $q=1$, every chosen marked conflict is
witnessed by that anchor. Its neighbours in the link at $x$ are
independent, of size at most $h-4$ by the [critical link bound](../../critical_transfer/round4/Path20.md).
Hence $n-1\le R+h-4$, impossible since $R+h\le12$. Thus $q\ge2$,
there is no single-contact reimbursement, and $h+R\ge n+1$.

When $h+R=n+1$, the $n-1$ chosen neighbours outside $F$ leave room
for exactly two contacts. They form an independent dominating pair
in the marked link. Indeed every other link position is one of the
chosen marked conflicts. Call the pair $a,b$. Split the remaining
positions into those seeing only $a$, only $b$, and both. Each class
has at least two members. If either exclusive class had size at most
one, cutting $a,b$ together and discarding the edges from that anchor
to its exclusive class makes a bipartition possible with at most one
uncut edge. If the common class had size at most one, cut $a,b$
oppositely and discard its edges to $a$. These cuts use triangle
freeness, which allows further edges only between the exclusive classes.

This pair is unique. A disjoint dominating pair would need to contain
every common position and then misses both exclusive classes. A pair
sharing $a$ must use a $b$-only position and misses another such
position. The symmetric case is identical. The sum of the two link
degrees is at least $h$. Each anchor's own marked degree is at least
four plus its link degree here, by the same independence bound in
the reverse link. At most $9-\lceil h/2\rceil$ pure centres can
therefore use this pair.

For the zeros row count occurrences with $n\ge10$. At $h+R=11$ use
the unique-pair bound. At $h+R=12$ use $\lfloor5h/2\rfloor$ since
each occurrence needs two marked neighbours of $x$ seeing the pure
centre, with at most five such centres per neighbour. For the rare
row count $n\ge11$, possible only at $h+R=12$ with equality, so
use the unique-pair bound there. These are separate upper bounds on
the same host. Neither assumes that $n=11$ is impossible.

## Integer certificates

[Pure.json.gz](Pure.json.gz) lists a special-case flag, a list of points
and a chain of $(W_{\max},V_{\max},B_{\max},\lambda)$ for each group.
The table in [Pure.py](Pure.py) has nonnegative column masses.
Equality prices are unrestricted and lower-bound prices nonnegative.
The bare row sums to $-2B$. At scale $s_0=10^{17}$, let $r$ be the
largest positive excess of a column price over $s_0$ times its bare
entry, or zero. The [20,000 mass bound](Contact.md) is unchanged.
For every individual right side $b_0$ this gives

$$
 B\le \left\lfloor\frac{20000r-\lambda\cdot b_0}{2s_0}\right\rfloor.
$$

[Closure.py](Closure.py) computes the price excess twice, in column
and row order. It drops every point with negative upper bound and
uses the largest remaining bound for the next step. Across twelve
groups all 27 prices are verified with integers. In particular the
saturated case at $X=101$ gives successive caps $16,10,8,-250$.
The negative cap contradicts nonnegativity of the bare edge count.
