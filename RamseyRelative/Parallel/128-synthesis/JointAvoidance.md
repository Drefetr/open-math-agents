# A common witness for differently funded rows

The independent-set screen of [EnforcementPrice](EnforcementPrice.md)
can hold for **every independent set after every deletion** and
still miss a linear order gain. This happens even at diameter two.
Two overlapping rows suffice, and on the profitable opening
all rows earning the full individual credit share an entire fibre.
The obstruction is the absence of one selection simultaneously
avoiding both rows.

## 1. A union price

Let $K$ be any four-clique-free graph at intrinsic safe cap at most
$c$. Safety excludes bare edges and triangles. Write
$$
 h=L(c)-|K|,\qquad f(U)=c-\max\{|T|:T\text{ safe in }K,\ T\cap U=\varnothing\}.
$$
Here $L(c)$ is maximum order at that cap. **Keep tips in $U$**
when computing the maximum. The set $U$ need not be independent.

In a maximum-order first failure one can use $K=G-D$, $c=C$,
$h=|D|$. For a join after opening $p,q$ with preliminary deletion
$Y$, further deletion $Z$ and achieved cap $c=C-d$, $d>0$, use
$$
              h=|Y|+|Z|-b_d,\qquad b_d=L(C)-M(C-d)-2 .
$$
This is exact by smaller-cap comparison. In both applications
compute $f$ in the **same finished graph** with all its actual tips.

Take independent rows $I_i$ in $K$, allowing intersections, and
positive integer multiplicities $w_i$. Add mutually nonadjacent
sites, $w_i$ seeing precisely $I_i$. Write $U_J=\bigcup_{i\in J} I_i$
and $w(J)=\sum_{i\in J}w_i$. The output rank is exactly
$$
                c+\max_{J}\{w(J)-f(U_J)\},                       \tag{1}
$$
including the empty choice. Indeed every added edge is bare and
no old support changes. After choosing the represented types one
can take all their sites with a largest safe selection avoiding
their union. Conversely each output selection obeys that bound.

Consequently any list of total weight $h+1$ forces a nonempty $J$
with $f(U_J)<w(J)$. One type gives the individual bound $f(I)\le h$.
For two rows with prices $a=f(I)$ and $b=f(J)$, the optimal
total number installable on these two types, allowing zero copies,
is
$$
                  \min\{a+b,f(I\cup J)\}.                        \tag{2}
$$
Indeed the singleton capacities and their one joint capacity are
all the inequalities, and a missing type causes no problem by
monotonicity. Thus whenever $a+b>h$, there is **one** safe set of
size at least $c-h$ missing both, even when they have edges between
them. At a one-drop join an installed total above $h$ is already a
smaller-cap contradiction.

### The mark tie saves a site

More generally use **any** upper bound $h$ on the number of these
sites installable at the target cap. In particular take $G$ of
maximum order and then minimum marks at cap $C$, and $K=G-D$
where $D$ meets a marked edge. Now use $c=C$ and $h=|D|-1$ in
all these conclusions. Indeed every added contact is bare, so
even $|D|$ sites would restore order with strictly fewer marks.
The same adjustment applies to a same-cap join whenever the net
mark count has already fallen. It is not needed or assumed at a
smaller cap.

For example, for *every* such $D$ and any two independent sets
of the remainder, if their separate avoidance losses sum to at
least $|D|$, then **one intrinsic safe set of size at least
$C-|D|+1$ avoids both**. This includes rows using opposite ends
of any number of old edges. Applying the single-row test to
their union is generally illegal.

### A sharp simultaneous statement

Suppose $h\ge1$. List $h+1$ independent rows in an order satisfying
$$
                      f(I_j)\ge\min(j,h).
$$
Then one safe set of size exactly $c-h$ misses them all. Every
nonempty proper sublist of size $s$ has largest index at least $s$,
so its union costs at least $s$. By (1) the full union costs at
most $h$, and the last row gives equality. In particular any
$h+1$ rows earning $h$ each have this property. Any shorter list
of full-price rows can be padded by repetitions.

At an opening costing $h$, it therefore suffices to find one row
of full price and $h$ other rows with the indicated ascending prices
whose union hits every size-$(c-h)$ selection. The partial choices
are already paid for. In the language of the join price, one can
apply [EnforcementPrice (5)](EnforcementPrice.md) to the **union**
as well as to each row, since that support-loss identity only tests
avoidance. For the union, maximize among avoiding sets before deletion
even if vertices in the union are adjacent. Each full-price row
individually may have many witnesses.

## 2. A test using only contacts into one row

Fix an independent $I$ with $f(I)=h\ge1$. Take $h$ independent
lists $P_j$ outside $I$, possibly empty. Write
$D_j=N(P_j)\cap I$. If for every nonempty index set $J$
$$
                    |J|+\left|\bigcap_{j\in J}D_j\right|\le h,    \tag{3}
$$
one safe set of size $c-h$ avoids $I$ and **all** lists.

Use one site on $I$ and one on each $P_j\cup(I-D_j)$. A proper
subfamily containing the first site is paid for by $f(I)=h$.
For a subfamily of the other sites, any avoiding selection can
meet $I$ only inside the intersection in (3). Discarding that
intersection leaves size at most $c-h$, so this subfamily too
is paid for. Apply (1). Thus every cover of the size-$(c-h)$
avoiding selections by $h$ independent lists forces a complete
bipartite incidence pattern between lists and row points with
shore sizes summing to at least $h+1$. Adjacency here means that
the row point has an actual neighbour on the list.

An equivalent convenient way to check (3) is
$$
       |\{j:X\subseteq D_j\}|\le h-|X|
       \quad(\varnothing\ne X\subseteq I\text{ contained in some }D_j).
$$
For example one can simultaneously avoid any $s\le h$ prescribed
outsiders each with at most $h-s$ neighbours in $I$, by singleton
lists and empty padding. This also holds for $s$ independent lists
with that bound on each whole neighbourhood. The intersection
test allows much larger individual neighbourhoods.

## 3. All single-row screens can pass at every depth

Use the following fixed triangle-free base $F$ with labels $0$ through
$9$. Each line lists neighbours of larger index.

    0   3 6 9
    1   2 3 7 9
    2   5 6 8
    3   4 8
    4   5 7
    5   9
    6   7
    7   8
    8   9

Use a positive integer $t$ and replace every label by $t$ independent
vertices with complete contacts over each old edge, obtaining $G_t$.
The base has diameter two and is triangle-free, by direct inspection.
Both properties persist. Its complete maximal independent set table
is below, with strings denoting sets of single digits.

| Size | Maximal independent sets |
| --- | --- |
| 4 | 0148, 0158, 2379, 1468, 1568 |
| 3 | 024, 027, 057, 249, 369, 469, 356, 357 |

For a direct derivation, split on vertex 0. Through 0 take maximal
independent sets in the remaining graph on 124578. Without 0 take
maximal sets on 123456789 meeting 369. The [verifier](joint_avoidance.py)
checks the full table and the disjoint partners below.

Every listed set misses some listed four-set. For example 0148
misses 2379, and 369 misses 0148. Projection to occupied classes
therefore proves cap $c=4t$ and gives a disjoint maximum for **every**
independent set of $G_t$. For any deletion $D$ and any independent
set in the remainder take a disjoint original maximum and drop
$D$. It retains at least $c-|D|$ points and is intrinsically safe
since the graph is triangle-free. This proves all the individual
screens, including for arbitrary partial deletions of classes.

### A common opening that gains $t$

Delete class 0, paying $t$, and call the result $K$. Its cap is
still $4t$. Here $t$ is the opening cost relative to $G_t$, not
an assumption that $L(4t)=10t$. Use the full fibres on
$$
                       I=469,\qquad J=356 .
$$
The maximal independent sets of the remaining base are
$$
               2379,\ 1468,\ 1568,\ 249,\ 369,\ 469,\ 356,\ 357 .
$$
Both rows hit all three four-sets, so each earns exactly $t$ by
the individual screen. Outside their union only 1278 remains,
inducing a four-cycle. Thus $f(I\cup J)=2t$. Install $t$ sites
on each row by (2). This gives **order $11t$ at unchanged cap
$4t$**, with no edges between the new sites.

In fact $2t$ is optimal for mutually nonadjacent sites with independent
rows on this opening. Every used row must hit every maximum. Its
projection must therefore extend to a listed maximal set hitting
all three four-sets, necessarily 369, 469 or 356. All miss 18,
so all new sites can accompany these two entire classes. Moreover
each of the three candidate projections meets at least one four-set
only at 6. Hence any row earning $t$ must contain the *entire*
class 6, since otherwise that four-set retains more than $3t$
points outside the row. Even two disjoint transversals are impossible
for $t=1$. The gain survives this common intersection because the
sites themselves are independent.

Thus the individual enforcement tests at all depths do not imply
even the two-row price. These controls lie below maximum order by
the construction itself. The remaining existence question is whether
an actual first failure must admit an opening with a profitable
family in (1), possibly after a link join. No universal assertion
or numerical Ramsey threshold follows here.
