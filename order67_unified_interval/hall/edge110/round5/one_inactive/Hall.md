# A Hall bound for a mixed exterior

In the [reduced setting](README.md) let $Z=e+2B$ be the excess of **all** induced edges in $A$. Write $k_y,t_y$ for the total and marked contacts of $y$ into $A$, $N=|\{y:k_y\ge3\}|$, $c=\sum t_y$ and $u$ for the active ambient degree deficit. Then

$$
  1320 Z+900u+150N+39c\le39540.                       \tag{1}
$$

All prices below are doubled relative to [the previous score](../../../../critical_transfer/round3/README.md). No restriction on the marked degree of an exterior vertex enters (1). At $Z=28$, with $B\le4$, restoration gives $N\ge15$ and hence $c\le8$. We will also keep individual charges to rule out this last small cut.

## Private groups and score

Use the [private cap audit](../../../../integration/round3/Private.md) with 40 at order 16 for eight anchors. For a safe set $S$ of $d$ active anchors, let $r$ count reached exterior vertices, $w$ sum hit multiplicities clipped at two, and $l$ count single hits on marked spokes. Set
$$
 W=60(r+w)-24l.
$$
An added anchor increases $W$ by at most 120 per added incidence, even on changing a marked singleton into a multiple.

At each anchor the marked singletons induce a triangle-free graph of order at most five. Split into a larger independent part for the unhit set and a smaller independent part for the private group, discarding one vertex before splitting a five-cycle. A bare singleton there misses all the others. Write $i,b$ for the total sizes of the two selected parts, $P$ for the bare singles and $q=r-i$. We have $5i\ge2l$ and $2i+b-l\ge[l>0]$.

In a comparison graph keep the bare edges and all red edges of a good red-blue colouring. An independent selection from the unhit set (misses and first parts) and any $s$ private groups (bare singles and second parts) joins the other $d-s$ anchors safely. In particular first parts at the same retained anchor are independent in the ambient graph. Thus the independence bound is $13-d+s$. The groups have size at most $\min(5,14-d)$. With $C$ the private cap at unhit order $42-q$, $P+b\le C$ and
$$
 r-2l/5\ge q,\qquad w=2r-l-P\ge\max(q,2q-C)+[l>0].
$$

With $z$ extra unhit positions and $a$ extra private positions satisfying the same comparisons, take the minimum
$$
 f(d,z,a)=\min_q\bigl(q+\max(q,2q-C(d,42-q+z)+a)\bigr).
$$
Use $0\le42-q$ with $42-q+z$ at most the maximum unhit order. [Hall.py](Hall.py) contains the cap rows. Write $f(d)=f(d,0,0)$, with values $52,63,75,84,96,113$ for $d=8,\ldots,13$. We have $W\ge60 f(d)$.

## Exchanges at a single incidence

Use $J=G[A]$, $L_v=N_J(v)$, $d_v=|L_v|\in[8,12]$ and $T_v=13-d_v$. In the link of $v$ use anchors $L_v$ and put $R_v=W(L_v)-60f(d_v)$. It is nonnegative. For an exterior $y$ with $k=2,3$ and $t\le1$ all its contacts are mutually nonadjacent. An edge between two contacts would mark both spokes. In pricing $vy$ call the other contacts partners. For partner $x$ set $h=|L_x\cap L_v|$. At $h=1$ call the direction blocked if the spoke from $x$ to the common position is bare. A free partner has $h=0$ or an unblocked $h=1$.

Use the greatest of the following lower bounds on $R_v/60$, including zero. These are separate comparisons.

* For any $i\le T_v$ free partners add them as anchors. They preserve safety. Take $f(d_v+i)-f(d_v)-2\sum T_x$.
* For $d_v=9,10$, any partner with $h=1$, or $h=2$ and $d_x\le9$, earns one. At $l>0$ this is already in the split. Otherwise adjoin $x$ to the private group of a common anchor, choosing the bare spoke if there is one. At $h=2$ there is at most one since $x$ has eight marked internal neighbours. The old bare group misses $x$. Dropping that anchor leaves at most one contact in the remaining anchors and it is marked. The enlarged group is independent and has size at most $14-d_v\le5$. The comparison on $Y$ with $x$ gives $f(d_v,0,1)=f(d_v)+1$.
* Put all $h=0$ partners in the unhit set. **If $t=0$**, also put one unblocked $h=1$ partner there if available. With $z$ additions use $f(d_v,z,0)-f(d_v)$.

The first two rules and the zero intersections follow [Bare](../../../../critical_transfer/round3/Bare.md). A good colouring on $Y$ enlarged by up to two active vertices exists by the witness order floor. For the extra unit intersection the choice of colouring matters.

### Prescribing the shared anchor

Let $x$ be the one unblocked unit partner, meeting the anchor $a$. It meets $a$ on a marked edge. In a selection containing $x$, a triangle with a retained anchor can now arise if a chosen first-part vertex at $a$ is adjacent to $x$. Require every such potential edge from $x$ to be **red** in the comparison. These edges are marked by the triangle at $a$. Their endpoints in $Y$ are independent.

Start with any good colouring on $Y$. Since $xy$ is **bare**, at most four of the at most five exterior neighbours of $x$ are marked neighbours. The link on those four or fewer positions is triangle-free. Normally one can two-colour the positions properly with all the prescribed independent positions red, and use these colours on the spokes. A failure requires two prescribed positions in the same component at odd distance at least three. The link must be a four-vertex path with both ends prescribed. Interchange the two colours throughout $Y$ if needed so the middle edge is red, then give the four spokes colours red, blue, blue, red. Other added partners miss all anchors, are nonadjacent to $x$ and one another, and have bipartite links into $Y$ by the same four-position bound. The required comparison follows. This uses bareness just at this exterior row, even if the rest of $Y$ contains many marked edges. For $t=1$ we omit the new option.

Let $g_{vy}$ be the maximum gain in units of 60. Pay $60g_{vy}/T_v$ at this incidence, using zero on rows not tested. Each centre has $T_v-\sigma_v$ exterior incidences where $\sigma_v$ is its degree deficit. Total payments there are at most $R_v$ at every deficit location. Different comparisons prove bounds on the same numerical score.

## Summing the charges

For $y$ write $D'$ for the sum of $d_v$ over its contacts, $L$ for the sum on its marked contacts. Across the **same 25 links** let $\eta$ be $D'$ minus the union order of the $L_v$, $T$ the total multiplicity beyond two, and $M$ the number hit once by a marked contact. The loss from $120D'$ is
$$
 \ell_y=60(\eta+T)+24M.
$$
Take signed prices $p_8,\ldots,p_{12}=60,120,120,90,-420$ without any bare-degree deduction. Charge
$$
 C_y=120-\sum_{v\sim y,\ v\in A}p_{d_v}+\ell_y+
       \sum_{v\sim y,\ v\in A}60g_{vy}/T_v.
$$
By double counting incidences the sum of charges plus all unpaid remainders $R_v-\sum_y60g_{vy}/T_v$ equals
$$
 39540-1320Z-\sum_v\sigma_v(120d_v-p_{d_v}).
$$
Indeed $T_v(120d_v-p_{d_v})+1320(d_v-8)=1380+60f(d_v)$ and $25\cdot1380+42\cdot120=39540$. Each deficit costs at least 900.

## Exact local verification

[Hall.csv](Hall.csv) gives the following lower bound at every $(k,t)$,
$$
 C_y\ge150[k\ge3]+39t.
$$
The last column gives the signed difference from twice the old clipped baseline. It is allowed to be negative. No old bare-endpoint fee is added.

For the independent rows $k=2,3$ with $t\le1$, $\eta+T$ equals the sum of the pair intersections. Clip each at three for exchange options. At $h=1$ there cannot be two blocked directions. Indeed if both spokes to $a$ were bare, $L_v\cup L_x$ would miss $L_a$, forcing $h\ge9+9+10-25=3$. A blocker has degree at least nine. If a nine blocks twice the same bare spoke is used twice, giving a triple intersection. Put $\tau=1$ then, zero otherwise. By inclusion-exclusion and independence the true sum is at least
$$
 H'=\max\bigl(\sum\min(h,3),D'-25+k+\tau\bigr).
$$
For one marked contact at least its degree minus the true pair sum is singly hit there. Thus a lower loss is $60H'+24t(\min d_v-H')_+$ by monotonicity. Enumerate sorted degrees, clipped intersections and the possible blocker on each unit intersection. Use both directions of the same pair. The 84 pair patterns have minima 0 and 167, and the 6,284 triple patterns 150 and 216.

Otherwise take $U=25-k+t[t\ge2]$, $h=(D'-U)_+$. The union fits in $U$ since bare contacts are isolated among contacts. Use
$$
 60(h+(D'-2U)_+)+24(L-2h)_+.
$$
Indeed at most $2\eta$ hits are repeated and the expression is nondecreasing in $\eta\ge h$. At fixed sums within the two contact classes maximise their price sums by adding one degree at a time. These finite tests and 2,140 coloured link prescriptions use only integers. Summing proves (1).

## Consequence at 114 edges

At $Z\ge30$ the budget is negative. At $Z=28$ it is at most 2,580. For $B\le4$ import the [restored eight](../../round4/four_bare/Restore.md) as transferred in [Reprice](../../../../integration/round4/Reprice.md). Among 28 positions of weight at most two the comparison would yield a safe eight of cost at most sixteen by $R(3,8)=28$, so $N\ge15$. At $c\ge9$ the charge is at least $2250+351=2601$.

For the reduced support with $1\le42-H\le8$ there is a positive marked exterior degree. By [SmallCut](../../../../simultaneous_selection/transition/SmallCut.md) at $c\le8$ there is exactly one such position and $5\le c\le8$. All its marked neighbours are active. Its row has $k\ge5$ and costs at least 780 by the table. The other fourteen reservations bring this to at least 2,880. This excludes $Z=28$ at both $(e,B)=(20,4)$ and $(22,3)$ without restricting the inactive degrees or mixed-high population.
