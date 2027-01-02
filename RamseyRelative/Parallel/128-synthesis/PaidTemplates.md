# Paying for a template with selection-dependent returns

[UniformReturns](UniformReturns.md) buys a fixed rank drop. Charging the entire independence number of a proposed bank on top of that drop would be dominated by disjoint Ramsey recovery. Here the payment only has to buy the sites that can coexist with the exterior selection. We give a simultaneous sampling test, then two separations. One uses the exact diamond records from the packing. The other makes even the original maximum rank insensitive to any prescribed finite deletion budget.

## 1. A common payment with variable demand

Let $G$ be four-clique-free of order $n$ and safe cap $C$. Safety forbids bare edges and triangles. Pay $Y$ and write $H=G-Y$. Use labels $A\subseteq V(G)$, including possibly points already paid. Give each $x$ a list $Z_x\subseteq V(H)$ and put $P_x=(\{x\}\cap V(H))\cup Z_x$.

Prepare a triangle-free template $Q$ of order $m$. Site $v$ sees an independent row $D_v$ of $H$, with disjoint rows across template edges. After choosing a sample $S\subseteq A$, pay the union $P(S)$ of its packages $P_x$. Install $Q$ on the remainder with rows restricted to surviving points. All new contacts are bare, and the sites cannot supply tips to old edges. This last condition matters for spending the lists.

For each intrinsically safe $T$ of $H$ put
$$
 Q_T=Q[\{v:D_v\cap T=\varnothing\}],\qquad
 h(T)=j+\alpha(Q_T),\qquad 0\le j\le C.
$$
Let $B(T)$ consist of labels outside $T$ with no original bare neighbour in $T$ and such that **every** edge of $T$ tipped by the label has all its tips in $H$ on that label's list (allow the label itself too). For a subset $J$ of these labels call it admissible if it contains no original bare edge, no edge tipped by $T$ and no triangle. Independent sets in $G$ suffice.

**Test.** For each $T$ require at least one of the following.

* $T$ loses a point or all tips of one of its edges on paying $P(S)$.
* $S\cap B(T)$ has an admissible subset of size at least $h(T)$.
* $|T|\le C-h(T)$ by an independent bound or by direct count.

Then the output has cap at most $C-j$ and order
$$
                       n-|Y|-|P(S)|+m .                         \tag{1}
$$
Indeed every output exterior is intrinsic in $H-P(S)$ and hence in $H$. In the second case all chosen labels return together in $G$. A triangle with one returned label would require a selected opposite edge whose tips have all been paid, and the two- and three-label tests are exactly admissibility. Thus $|T|\le C-h(T)$. The actual sites contribute at most $\alpha(Q_T)$. In particular the test needs no compatibility across different choices of returns. The sample, rows and template are common.

For a surviving $T$, the second condition implies the third. It is useful as a **proof** of the rank bound when direct enumeration of excesses is unavailable. At a least failure the strict payment for $j>0$ is $|Y|+|P(S)|< n-M(C-j)+m$. At maximum order and $j=0$ it is $|Y|+|P(S)|<m$.

### A fractional sufficient test with shared physical costs

Sample labels independently with probabilities $p_x$. For each tested $T$ take a fixed independent subset $I_T\subseteq B(T)$ and a disjoint set of labels $K_T$ each of whose individual packages kills $T$ as in the first test. Write
$$
 f_T=\prod_{x\in K_T}(1-p_x)
       \sum_{i<h(T)}[z^i]\prod_{x\in I_T}(1-p_x+p_xz).
$$
If no such independent subset suffices, one can still use the empty subset. Omit traces already bounded. Each other trace fails the two indicated tests with probability at most $f_T$. Repair a failure by paying one point of $T$ or deleting enough sites to reduce $\alpha(Q_T)$ to at most $C-j-|T|$ if feasible. Let $c_T$ be the cheaper available cost, using infinity when neither is possible. In particular an empty exterior requires $\alpha(Q)\le C-j$ or a separate site payment. Treat $0\cdot\infty$ as zero for impossible failures.

A sufficient upper bound on the payment including $Y$ is
$$
 |Y|+\left\lfloor
 \sum_{w\in H}\left(1-\prod_{x:w\in P_x}(1-p_x)\right)
       +\sum_T c_T f_T\right\rfloor .                             \tag{2}
$$
Here site omissions count against (1) just like old deletions. This follows by expectation, taking the union of the repairs. Further deletions can only remove eligible selections or lower their site demand. The list test stays valid. One may charge a single common repair for a cluster with probability at most $\min(1,\sum f_T)$ on that cluster. Formula (2) is a sufficient bound, not a claim that the best law is independent.

## 2. A diamond payment that cannot be skipped

Use $p$ disjoint gadgets. Each has vertices $x,z,u,v,y,b,d,w$ and edges
$$
              xu,xv,zu,zv,uv,vy,yb,bd,dx,zw .
$$
The original cap is four per gadget. At most one each of $x,d$ and $z,w$ can occur. Among $u,v,y,b$ at most three occur, and taking three requires $u,v,b$, excluding both tips and $d$. The set $u,v,b,w$ attains four.

Choose $0\le j<p$ and put $r=p-j$. Pay all $x$ and the $d$ of $j$ gadgets initially. Sample every $x$ with $Z_x=\{z\}$ in its gadget. Each opposite edge $uv$ loses its only remaining tip. The remaining graph per intact gadget is the path $u,v,y,b,d$ and the isolated $w$. It has rank four, falling to three without $d$.

Take a triangle-free Ramsey extremizer at independence $r$ and designate a maximum independent set of $r$ anchors. Use its nonanchors as $Q$. Identify the anchors with the surviving $d$ points and keep the extremizer's incidences. Adjacent sites have disjoint rows. By adjoining unrequested anchors, every independent site selection requests at least its size in anchors. This is the [anchor argument](GroupedReturns.md). Thus $h(T)$ is at most the number of gadgets whose $d$ is absent from $T$, counting deleted ones. Those very $x$ belong to $B(T)$ and are independent. The test gives cap $4p-j$ and net order change
$$
                        M(r)-r-2p-j .
$$
Equality of cap follows from the exterior. For $j=\lfloor p/2\rfloor$ the gain is superlinear. A disjoint template on this same exterior cannot add even one point at the target.

**Every listed payment is necessary with these rows.** The Ramsey extremizer has a maximum independent set avoiding all anchors. Otherwise add a vertex seeing precisely the anchors to contradict extremality. So $Q$ alone has an independent $r$-set. Avoid every $d$ and take three points per gadget after paying $z$, for instance $u,y,w$. For each unpaid $z$ take $u,v,b,w$ instead. All $r$ sites can still be taken, giving excess exactly the number of unpaid tips. The payments concern actual diamond supports, not arbitrary trace data.

This control has a cheap escape at greater depth. Deleting all $d$ as well gives cap $3p$ at cost $3p$, less than $M(p)$ for large $p$. It is therefore important to check the price of that escape.

## 3. Making direct deletion expensive

Here is a second, triangle-free control. It separates variable recovery from **all** deletions up to a specified budget $k$, which can for example be $M(p)$. Put $t=2k+2$. Choose $s$ with $M(s)-M(s-1)>k$. Such a jump exists by superlinear [Ramsey growth](RankLoss.md), without assuming monotone jumps. In a triangle-free extremizer $F$ at rank $s$, pick an edge $ab$. Each endpoint belongs to some maximum independent set, since removing the vertex leaves order above $M(s-1)$.

For one module take independent contacts $d_1,\ldots,d_t$ and a private copy of $F$ per pair $i<q$. In that copy join $d_i$ to the neighbours of $a$ and $d_q$ to the neighbours of $b$. Add an owner $x$ seeing all contacts. There are no other edges. This is triangle-free because each contact sees independent sets in separate copies. Write $f=s\binom t2$.

* Selecting $h$ contacts costs at least $\binom h2$ points across the copies. In a doubly requested copy a maximum avoiding both neighbourhoods would have to contain both adjacent endpoints. The module therefore has rank at most $f+1$, attained with $x$ or with any single contact. Without both owner and contacts the rank is $f$.
* Even after opening $x$ and paying **any** $k$ more points the rank is still $f+1$. At most $2k$ indices are touched by a deleted contact or a deletion inside an incident copy. Choose an untouched index and take its contact. Its incident copies admit full maxima through the corresponding endpoint. Other copies retain rank $s$ by the jump, even after the entire budget.

Take $p$ modules and open all owners. Use the same Ramsey template at $r=p$, replacing each anchor point in its rows by the entire corresponding contact group. There are no list payments. Each missed group permits its owner to return, so §1 gives the original cap and net gain $M(p)-2p$. Again no disjoint addition pays on the same exterior. The **original** graph also resists every deletion of at most $k$ vertices even for a single rank drop, by the second bullet applied in each module.

The two controls isolate different features. The second does not need any diamond payments. Neither is claimed at first-failure order. In particular $k=M(p)$ need not cover the true jump at the much larger cap $p(f+1)$. Indeed at a least failure disconnected modules of these ranks are impossible by smaller-cap comparison on each module and disjoint union of triangle-free extremizers.

## 4. A first-failure screen

For any independent $I$ of $q>0$ sites, delete all their contacts $D(I)$ along with $Y$ and the actual paid union. Every intrinsic exterior selection left can accompany $I$. Consequently an output cap proof already proves a direct deletion at depth $j+q$ if
$$
        |Y|+|P(S)|+|D(I)| < n-M(C-j-q).
$$
Use surviving sites and rows if there were repairs in (2). This is [BankReturns](BankReturns.md) on the very same output. In particular if $m$ sites strictly fund the output, avoiding this dominance requires
$$
        |D(I)| > M(C-j)-M(C-j-q)-m .
$$
For $m=M(q)-q$, $q\le (C-j)/2$ and $C-j-q\ge3$, the [ordinary merge](../111-synthesis/Bridge.md) makes the right side at least $2q+1$. Thus single-point anchors alone cannot provide a new route at this price. The large groups of §3 address the width condition, without proving existence of suitable groups in a least failure.

The [checks](paid_templates.py) exercise the variable demand, actual support deletion, package probabilities and the selector construction.
