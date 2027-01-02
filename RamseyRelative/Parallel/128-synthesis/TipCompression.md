# Compressing adjacent common tips in the return price

**Follow-up.** [SharedTipDeletion](SharedTipDeletion.md) supersedes (1) at maximum order by spending the surplus on a further deletion. The construction below keeps the host intact, which matters for the mark bill in (2).

A matching **inside** a common neighbourhood increases its required order. The reason is asymmetric. When only one side of a copy installation is selected it may have to pay both endpoints of a lost edge. When both sides occur the opposite copy forces at most one endpoint to be present. The individual deficits pay the difference.

## Order theorem

Let $H$ be four-clique-free of intrinsic safe cap at most $C$. Safe sets exclude bare edges and triangles. Fix two nonadjacent vertices $x,y$. Over safe sets of $H$ put
$$
 d_i=C-\max_{S\ni i}|S|,\qquad a=C-\max_{S\supseteq\{x,y\}}|S|.
$$
Write $K=N(x)\cap N(y)$, $t=|K|$ and $\nu$ for the matching number of $H[K]$.

If $|H|=L(C)-k$ and $d_x+d_y\ge k+1$, then
$$
 \boxed{\quad t\ge a+2+\min(\nu,d_x+d_y-k-1).\quad}                 \tag{1}
$$
Here $L(C)$ is maximum order at this cap. This applies to **any** deletion of $k$ vertices in a maximum-order graph and uses $L(C)=M(C)$ below a least failure. In particular, if $t<a+1+d_x+d_y-k$, removing at most $2(t-a-2)$ common points leaves an independent common neighbourhood, by taking the endpoints of a maximum matching.

At the greedy marked opening of [PairedDepth](PairedDepth.md), with $k$ deletions and $d_x+d_y\ge k$, one has the stronger
$$
 t\ge a+2+\min(\nu,d_x+d_y-k)                                      \tag{2}
$$
whenever $\nu>0$. At $\nu=0$ retain the possible one-unit exception in that paper.

## Construction at a trial price

Take $n$ new sites and assume
$$
 d_x+d_y\ge n,\qquad \max_i d_i\le a\le n-1 .
$$
These ensure $d_i\ge1$. Put $b=n-1-a$ and $z=\min(\nu,d_x+d_y-n)$. Suppose $t\le a+1+z$. We construct an output of cap at most $C$ gaining all $n$ sites.

Choose integers $z_i\ge0$ summing to $z$ with $2z_i\le d_i-b$. This is possible since $d_i\ge n-a=b+1$ and
$$
 \sum_i\lfloor(d_i-b)/2\rfloor\ge (d_x+d_y)/2-b-1
 \ge d_x+d_y-n
$$
by $d_x+d_y\le2a$. Choose site counts $h_x+h_y=n$ with
$$
 \max(1,b+z_i)\le h_i\le d_i-z_i.
$$
The upper bounds sum to at least $n$. For $b>0$ the lower bounds sum to $2b+z\le 2b+2a-n=n-2$. For $b=0$ they sum to at most $z+2\le n$.

Make a line of $a+1$ slots. Place $z_x$ disjoint matching edges at the left end, one edge per slot, and $z_y$ further disjoint matching edges at the right. Place all other points of $K$ singly in unused slots, allowing blanks. There is room by the assumed bound on $t$.

On side $x$, copy $i=1,\ldots,h_x$ sees $N(x)$ minus the contents of the first $i$ slots. On side $y$, copy $j=1,\ldots,h_y$ uses $N(y)$ minus the last $j$ slots. Join opposite copies exactly for $i+j\ge a+1$. Every join is bare since the omitted slots cover the line. Every row is safe, being inside a neighbourhood, so old statuses persist and the output is four-clique-free. Since $h_x\le a+1-z_y$ and symmetrically, no copy drops the opposite doubled slots.

Suppose a safe excess has old part $T$. On an occupied side let $l_i,p_i$ be the least and greatest selected indices and $q_i$ their selected count. Restore a missing pivot from its least selected copy by deleting the old selected points in its omitted slots and inserting the pivot. This works because the retained contacts of an originally bare edge stay bare and any retained triangle would already violate safety at that copy.

* With only side $i$ occupied the omissions cost at most $l_i+z_i$. Even if the pivot was already present, the resulting size is at least
  $C+1-q_i-(l_i+z_i-1)\ge C+1-h_i-z_i>C-d_i$.
* With both sides occupied the bare joins give $p_x+p_y\le a$. The two least omission lists are disjoint. Each omitted slot is fully retained by the opposite selected copy, so **at most one of its points is in $T$**, even for a doubled slot. Both restorations coexist by nonadjacency. The resulting size is at least
  $C+1-\sum_i(q_i+l_i-1)\ge C+1-p_x-p_y>C-a$.

Both cases are impossible. More generally one can use arbitrary disjoint slot contents provided each side's length-$j$ prefix from its own end contains at most $j+d_i-h_i$ points and induces independence number at most $j$. The opposite copy forces independence on that entire prefix in the mixed case.

## Extremal applications

For (1) set $n=k+1$. The bound $a\le k$ follows by splitting $k+1$ unjoined full copies as in [TipSchedules](TipSchedules.md), using $d_i\le k$ from the one-pivot test. The construction would exceed $L(C)$.

For (2) set $n=k$ and use $a\le k-1$ from PairedDepth. The greedy opening loses at least $kD$ marks where $D$ is the largest remaining marked degree. Each site contributes at most $D$ marks since joins are bare. If $z>0$ a doubled slot is dropped by a site at its end, saving marked contacts since its points form an edge. If $z=0$ but $\nu>0$, put an endpoint of a common edge in the first slot to save a mark. Either way the same-order construction strictly reduces marks.

In a maximum-order least failure one can also use the upper price of PairedDepth. For the original $k$ deletions let $B_j=L(C)-M(C-j)$. Removing both pivots and their neighbourhoods leaves intrinsic rank at most $C-a-2$, since both can be inserted. Thus in (1)
$$
 B_{a+2}\le k+\deg_H(x)+\deg_H(y)-a-\min(\nu,d_x+d_y-k-1).
$$
This uses just one actual remainder. The lower price still requires sufficiently deep pivots.

## Separation from the independent-group test

Use the two-shore graph in [TipSchedules](TipSchedules.md) with $s\ge2$, **one** private leaf at $x$ and $s+2$ common bare neighbours. The same helper-leaf replacement gives
$$
 C=3s+7,\quad d_x=d_y=a=2s+1,\quad t=3s+2,\quad \nu=s.
$$
At trial budget $k=a$, (1) fails by one. The construction gains $2s+2$ sites. One may put all $s$ matched pairs on the left and the common bare points singly on the right, with $h_x=s,h_y=s+2$.

In contrast, the necessary witness inequality (2) of TipSchedules passes **every** allowed schedule at this price. For $p$ tests each intersection must have size at least $t-(k+3-2p)=s-2+2p$, plus both bare-contact charges. A common bare point costs twice and contributes only one to size. The remaining independent part has size at most $s$. Thus $p=1$ and the intersection is a whole shore. A joint maximum through both pivots using the other shore passes that test. This separates the sufficient certificates, without ruling out other ways to analyse their installed graphs. The control is below extremal order.

[Checks](tip_compression.py) test slot allocation, intrinsic projection and the weighted control ranks. This is a symbolic paper result.
