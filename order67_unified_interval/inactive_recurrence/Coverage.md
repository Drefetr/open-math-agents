# Private groups for a variable exterior

This argument requires only $a\ge22$ and the stated critical hypotheses. In particular it can be run without the transfer to order 24. Count every ambient edge of $G[A]$. Write $d_x$ for the **inner** degree at $x\in A$, $z_x=d_x-8$, $Z=\sum z_x=e+2b_{AA}$, $u=\sum_A(13-d_G(x))$, $m=m_{AI}+m_{AB}$. We prove all rows of [coverage.csv](coverage.csv),

$$
tZ+su+gm\le ca+R_0(67-a).
\tag{1}
$$

The column R is $R_0$, unrelated to the critical union. For example $a=24$ gives $106 Z+74u\le2910$ and $122Z+94u+32m\le3810$.

## Exterior independence

Take $Y=I\cup B$ or just $B$. A good colouring of the inherited marked graph exists there since it has at most twelve low vertices. The graph $F$ of inherited bare edges and one colour is triangle-free and each of its independent sets is safe in G. Choose a safe anchor set $S\subseteq A$ of size $d=8,\ldots,13$. Each anchor has at most five positions in $Y$ by its eight internal neighbours. Count distinct contacts $c_S$ and exterior vertices met once via a marked edge $l$. At each anchor choose a maximum G-independent subset of its marked singles. With $j$ the total chosen and $r_5$ the number of anchors with five marked singles, we have $5j\ge2l$, $l\le2j+r_5$ by triangle-freeness on each set of at most five singles. Put $q=c_S-j$.

Let $W$ consist of the selected singles and unreached vertices. Its order is $z=|Y|-q$. Group the bare singles by their unique anchor, counting $P$ members in total. Each group is independent in G. Every independent set of F on W and any $i$ groups has size at most $13-d+i$. Adjoin the other anchors to see this, using independence of the marked choices at each retained anchor to exclude a triangle. Thus groups have size at most $\min(5,14-d)$ and $r_5$ groups are empty. The triangle-free Ramsey bounds and the following **imported finite private-group bounds** apply by size of W.

| $d$ | maximum $z$ | caps on $P+r_5$ starting at maximum $z$ and descending by one |
|---:|---:|---|
|8|17|21, 27|
|9|13|18, 26, 30|
|10|8|24, 30, 33, 35|
|11|5|22, 26|
|12|2| |
|13|0| |

Use $d\min(5,14-d)$ at all remaining indices. These are the group inputs in the order-43 continuation through 28Contacts, with $43-q$ **replaced by $|Y|-q$**. The dependencies are on groups in a triangle-free graph satisfying the above independence inequality. They require neither lower bounds on exterior bare degrees nor an exchange at a root.

* For eight use 26Relations at 17, giving $21-2r_5$ for P. At 16 combine 28Contacts' 27 with the preliminary cap four on positive group excess over three, giving $P\le28-3r_5$.
* For nine use Order67Charge18 at 13 and 12 with deduction $2r_5$, and checkpoint 02's total positive excess over three at most three at 11.
* For ten use 02, Order67TenWalk and the FortyTwo group calculations. At seven combine the bound $31-3r_5$ with 24Coverage's 30 from excluding a quad together with seven triples, and the two-quad bound. The bounds at six and five include a deduction $3r_5$.
* For eleven use the Private44 and 01 bounds on triples, zero at five positions and at most four at four. Each empty group saves two.

This identifies exactly where the project's prior enumerations are used. Their historical replays are separate. No order-43 population theorem is assumed here.

## Pricing coverage

Write $w_2=\sum_{y\in Y}\min(2,|N(y)\cap S|)$. For the applicable cap $C$ above,

$$
w_2=2c_S-l-P\ge\max(q,2q-C),\qquad c_S-2l/5\ge q.
$$

For nonnegative weights $U,V$ write $X=U w_2+V(c_S-2l/5)$. Minimising the indicated lower bound over z gives $x_d$ in `coverage.floor`, with first argument $67-|Y|$. Adding a degree-$p$ anchor increases X by at most $(U+V)(13-p)$, even when a marked singleton becomes a multiple contact.

Use $Y=I\cup B$ and sum X over $S=N_{G[A]}(x)$ for all $x\in A$. For fixed $y\in Y$ let $d_1\le\cdots\le d_k$ be the inner degrees of its contacts in A and $j'$ the number of those contacts via marked edges. Let $D_y=\sum d_i$ and $L_y$ be the union size of their inner neighbourhoods. A bare contact has no neighbour among these contacts, so $L_y\le C_y=a-k+j'$. Set $\eta=D_y-L_y$. The contribution of y to the sum of X is

$$
(U+V)D_y - V\eta - (2V/5) M_y - U T_y ,
$$

where $M_y$ counts marked singleton hits among the roots and $T_y$ sums positive multiplicities above two. Thus $T_y\ge(D_y-2C_y)_+$ and $M_y\ge(\sum_{i\le j'}d_i-2\eta)_+$. The lower estimate on the subtracted terms is nondecreasing in $\eta$, so start at $(D_y-C_y)_+$.

When $k=2$, $j'<2$ and $\eta=0$, the contacts are nonadjacent with disjoint inner neighbourhoods. At either root its neighbourhood can be enlarged safely by the other contact. For root degree $d$ and partner degree $p$ charge

$$
\frac{(x_{d+1}-x_d-(U+V)(13-p))_+}{13-d}.
$$

This is a lower bound on the excess over $x_d$ divided by $13-d$. At most $13-d$ such payments use that root. All are affordable together without assuming simultaneous enlargements.

The checker proves for each exterior vertex that the subtracted terms plus payments are at least $\sum p_{d_i}+g j'-R_0$ with prices from the CSV. It tests all sorted degrees for $k\le5$, clearing denominators by 5 and 60. For $k\ge6$ use $6(p_d+g)-R_0\le (6d-a)V$ and $R_0\le aV$ to bound by $V(D_y-a)$. After summing, the payments cancel against the excesses. Each root has $13-d-\sigma$ exterior contacts with $\sigma=13-d_G(x)$. For each such pair the checker verifies

$$
(13-d-\sigma)((U+V)d-p_d)+t(d-8)+s\sigma\le c+x_d.
$$

Summing proves (1), including $d=13$ where the price is immaterial.

## Direct high contacts

Apply only the $w_2$ bound to $Y=B$. Write $w_d$ for its floor and $t_x$ for high contacts at x. For $H=33,\ldots,43$ the $w_8$ values are
$16,17,18,19,20,21,23,24,25,26,27$.
The table gives $w_d-(d-8)(13-d)\ge w_8+d-8$. Since $\sum_x w_{d_x}\le\sum_x d_x t_x$, using $t_x\le13-d_x$ proves

$$8(b_{AB}+m_{AB})\ge a\,w_8+Z.$$

This lower bound remains positive even when $K-13r$ is negative. At fixed a the exterior Y of (1) is unchanged when one high position becomes inactive. The direct bound loses at most $2a$ in eightfold units per step. The bound on Y applies before and after that step to the appropriate profiles independently.
