# Keeping the same groups through dense links

The earlier tips in [LastTips](LastTips.md) can be reserved before any attempt. This removes its mixed obstruction for the repeated packing theorem. The order comparison pays for **excluding** a set from all selections. An edge inside a witness may still use one of those vertices for its support. Give each reserved vertex one owner, and limit assignments per block. A failed attempt spends no reserved vertices.

## 1. Consequence at a least failure

Let $G$ be four-clique-free with safe cap $C$ and $n>M(C)$ at a least failing cap. Safety excludes triangles and bare edges. $M(c)$ is the largest order of a triangle-free graph with independence at most $c$. For fixed $\delta>0$ and fixed integer $a\ge1$, take any region of at least $\delta n$ vertices. Put $l=\log C$. For sufficiently large $C$ there are

* one independent set $W$ in the region, partitioned once into $b=\Theta(C/l)$ groups of $a$ vertices,
* $R=\Theta(C/l^3)$ disjoint selections of size at least $C-b/16+1$, intrinsically safe in successively smaller induced remainders,
* on each selection $q=\lfloor C^{1/4}/l^3\rfloor$ distinct whole groups with full blocking certificates.

Each certificate chooses one original blocker for each pivot of the group in that selection, either a bare neighbour or a pair completing a triangle. Its support consists of the blocker points and a surviving tip for **every** edge between them. Supports are disjoint outside $W$ within and across rounds. A selection avoids the supports of all other rounds. At least half the same groups each receive certificates on
$$
                   \Omega(C^{1/4}/l^5)
$$
different selections. There is no link sparsity, common-neighbour homogeneity or fan transversal hypothesis. The groups are chosen from independent pivots, not prescribed adjacent blocks.

In particular these are $\Omega(C^{5/4}/l^6)$ disjoint exterior supports at a single opening. The fresh openings of [FixedBatches](FixedBatches.md) gave more supports in total for fixed group size. Here repetitions concern exactly the same vertices.

## 2. Finite two-remainder rule

Use the setting of [RepeatedOpening §§1–2](RepeatedOpening.md#1-a-common-account-for-all-attempts), including $16\mid b$, $64aq\le b$, $j=b/16\le C$, $B_j=n-M(C-j)$ and smaller-cap comparison. This part even allows arbitrary anticomplete blocks of size at most $a$. Open their union $W$. Pay a preliminary deletion $Y$ and a disjoint reserve $Z$ outside $W$. Assign each member of $Z$ to a single pivot of $W$, writing $Z_x$ for its class. Put
$$
                m=\lceil 2Rq/b\rceil .
$$
Call an incidence $(x,uv)$ protected when $x$ tips $uv$ and at least $m$ points of $Z_x$ tip $uv$. In $H_0=G-(W\cup Y\cup Z)$ count the distinct supported edges $uv$ satisfying at least one of the following tests.

1. Some pivot $x$ tips $uv$ with an unprotected incidence.
2. There is a path $xuvy$ with different pivots $x,y$ in the same block.

Let $e$ be this count. The sufficient order test for the repeated conclusion with $R,q$ is
$$
 |W|+|Y|+|Z|+R(C+a^2q)+a^2(q-1)\lfloor 8e/b\rfloor < B_j.            \tag{1}
$$

**Which graph is used?** Maintain a search graph $H$, initially $H_0$, and a larger graph $K$ induced by $V(H)$ and the unused reserve. The comparison is always on $H$. While the bill is below $B_j$, it gives a selection $T$ of size at least $C-j+1$ intrinsically safe in $H$. This very $T$ is intrinsically safe in $K$ as well, since adding back vertices cannot make an edge of $T$ bare. No assertion about the cap of $K$ follows from the cap of $H$. All blockers are tested in $G$.

**Assignment rule.** Request at least $b/2$ blocks that have each received fewer than $m$ assignments. Inside one certificate, choose one blocker per pivot. For every edge used as a protected direct blocker choose one of its owner pivots among those using it that way, and supply a fresh tip from that owner's reserve. Each pivot needs at most one such tip in this attempt. At most $m-1$ of the owner's tips have been spent, so a choice exists even if the edge changes at every use. For all other witness edges use tips in $H-T$. In particular reserve tips are never needed for edges used only between blockers. Within a certificate repeated use of a live tip is allowed.

Greedily pack requested blocks with disjoint supports, using this rule. Different blocks cannot compete for a reserved tip. At $q$ successes remove $T$ and the assigned live tips from $H$, also retiring the assigned reserve tips in $K$. This costs at most $C+a^2q$ beyond the initial bill since each triangle-free witness on at most $2a$ points has at most $a^2$ edges. Retired reserve points were already paid. Both graphs shrink. Earlier selections and all their actual supports avoid every subsequent support.

**Stall.** If fewer than $q$ blocks pack, let $Q\subseteq T$ be the used witness points and $D\subseteq H-T$ the used live tips. Cancel all tentative reserve assignments. As in RepeatedOpening, extract $b/8$ disjoint lost edges. After $i<b/8$ choices remove $Q$ and the $2i$ endpoints temporarily from $T$. At most $j-1+|Q|+2i$ blocks have an individually insertible vertex there, by simultaneously returning one such point per block in $G$. Including skipped blocks, at most $j-1+2aq+3i+q<b/2$ are excluded. Take a remaining requested block and one blocker per vertex against the shortened selection.

Unless a witness edge requiring a live tip has all its current tips in $H$ inside $D$, this certificate extends the packing. Indeed protected direct edges still have their reserved tips, and all other edges then have live tips outside $D$. Each lost edge belongs to the list counted by $e$, since it is either an unprotected direct blocker or an edge between blockers, and it had support in $H$ by intrinsic safety. Delete **only** $D$ from $H$ and $K$. The matching edges become bare in $H$ even if some stay supported in $K$. This suffices because all later selections must be intrinsically safe in the smaller graph. The lost edges are never charged twice. This proves the stall term of (1).

**Balancing.** Let $r=\lfloor Rq/b\rfloor$. Until at least $b/2$ blocks have $r$ assignments request only blocks below $r$. Thereafter request all blocks below $m$. Before $R$ successes fewer than $Rq$ assignments have been made, so fewer than $b/2$ blocks can have reached $m$. If the first phase never ends, at the finish the total is strictly less than $br\le Rq$, impossible. This proves the repetitions and the upper quota simultaneously.

## 3. Choosing the reserve without knowing any selection

Use the sampling estimates in [LastTips §2](LastTips.md#2-what-the-same-opening-can-enforce-at-ramsey-order). We restate the inputs needed here. With $q$ as in §1 let
$$
 R=\lfloor c C/l^3\rfloor,\qquad S=\lfloor c' C^2/(q l^3)\rfloor,
 \qquad d=\xi C/(q l^3),\qquad H_* = C/(q^2 l^7).
$$
The opening and partition in that result have
$$
 |W|+R(C+a^2q)+S a^2(q-1)<B_j/2,\qquad B_j=\Omega(C^2/l^3).
$$
There is a list of at most $Sb/128$ exceptional or incidental edges. Outside that list every incidence $(x,uv)$ at a pivot with $uv$ supported in $G-W$ has at least $d/2$ original tips $y$ of $uv$ with
$|N_G(x)\cap N_G(y)|>H_*$. Each $y$ has at most $D_*=O(q^2 l^7)$ possible pivot partners satisfying this inequality. Every vertex has at most $\lceil10\log n\rceil$ neighbours in $W$. Thus at least $d/3$ of the eligible tips per incidence are outside $W$. These inputs depend only on original neighbourhoods. They do not use a stall history.

Independently at each exterior vertex with at least one eligible partner, reserve it with probability $\theta=\epsilon/l^2$ and give it to a uniformly chosen eligible partner. Take $\epsilon>0$ sufficiently small. Since $n=\Theta(C^2/l)$, the expected reserve size is at most $B_j/16$. With probability at least $3/4$ the reserve costs at most $B_j/4$. For each nonexceptional incidence the number of tips reserved to its own pivot has mean at least
$$
        \frac{d\theta}{3D_*}
           =\Omega\!\left(\frac{C}{q^3l^{12}}\right)
           =\Omega(q).
$$
For clarity the lower bound uses an upper estimate for $D_*$, and $q^4l^{12}\le C$. The required quota $m=O(q/l^2+1)$ is below half this mean eventually. The variables for this one incidence are independent indicators over distinct exterior vertices. The chance of missing its quota is at most $\exp(-\Omega(q))$ by the multiplicative Chernoff bound. There are at most $n^3$ incidences, so the union bound works even though different incidences compete for the same physical points. Consequently a single assignment protects them all within the price.

Take $Y=\varnothing$. Now $e\le Sb/128$, so (1) holds. The proof uses neither an equality between separately chosen extremizers nor a simultaneous choice of independently available rows. The reserve and its ownership are fixed before the first selection, and every successful assignment consumes actual distinct tips.

## 4. Why the two graphs matter

For $b$ singleton pivots $x_i$ and $r$ rounds, give each pivot $r$ private reserve tips. Make $r$ disjoint spine edges per pivot. Each such edge receives its pivot, all its private tips and one common exterior tip $z$ as common neighbours. Add no other edges. Open the pivots. In round $j$ select both endpoints of the $j$th edge at every pivot. These selections are intrinsically safe even with all reserve tips excluded from search because $z$ remains. With only live tips, at most one certificate per round can have disjoint support. With the reserve, all $b$ can be assigned in every round using a different private tip each time. Removing $z$ makes every remaining spine bare in the search graph while it can still have support in the larger graph. Thus the direction of the safety implication in §2 matters. This is a local control, not a claim about near-maximality or first-failure order.

The [checks](reserved_tips.py) test actual supports across changing selections, the separation between the two graphs and the quota rules. The remaining question is how to turn the resulting repeated certificates into a profitable return in the original graph. This result removes a packing obstruction, not the possibility of a first failure.
