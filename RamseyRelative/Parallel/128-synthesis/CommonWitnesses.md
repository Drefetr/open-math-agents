# Joining copies after one common deletion

The competitor test in [PoolOrder](PoolOrder.md) prices edges of a pool. We can also use **nonedges**. Join two copies when they have no common neighbour. A whole matching can use this operation simultaneously, even if the copies have many other contacts. Removing one vertex can free many pairs.

The result is a Hall condition in a single installation. In particular, at the tight linear price $r=k$, every matching of up to $\min(r,|A|-r)$ requests has distinct supporting points. The requests can be arbitrary pairs of labels. Even a distance-two bound for all those pairs would miss the obstruction.

## 1. A finite order formula

Take a maximum-order first failure $G$ of order $n=L(C)>M(C)$ at the least failing cap. After deleting $k$ vertices use the intrinsic graph $H$. Safety excludes bare edges and triangles. For a pool $A$ assume
$$
             C-|U|\ge p(q)\qquad
       (U\text{ safe in }H,\quad 0\le q\le |U\cap A|).
$$
Take integers $u,d\ge0$, $d\le C$, $u\le |A|$, with $p(q)\ge q+d$ through $u$. Put
$$
        B_0=0,\qquad B_d=n-M(C-d)\quad(d>0),\qquad
        \sigma=k-B_d-u.
$$
Doubling any $u$ labels by ordinary independent twins shows $\sigma\ge0$. Indeed projections of safe sets remain safe, at most $u$ labels repeat, and the resulting graph has cap at most $C-d$. For $d>0$ use smaller-cap comparison, and at $d=0$ use maximum order. In the eligible case $p(q)\ge q$ through the intrinsic rank $r$ of $H[A]$, one may always take $(u,d)=(r,0)$. One may also use $u=r-d$ whenever the surplus test of PoolOrder holds, or increase $u$ using the flat lower bound $p(r)$ for larger counts if $p$ is nondecreasing.

**Initial installation.** Double a set $S\subseteq A$ once, obtaining a four-clique-free graph $P$ on the old vertices and copies $x'$ for $x\in S$. Require that every safe set projects to a safe set of $H$ by identifying copies with their originals. Ordinary twins work. So do the [simultaneous shore choices](ShoreCopies.md#2-simultaneous-installation) made in any fixed order with the isolate override there. All neighbourhoods below are measured in this one actual $P$.

Choose a deletion $Z\subseteq V(P)$, which can include copies. Let $F$ be a graph on $S$. In $P-Z$ add the missing edges $x'y'$ for $xy\in F$ with both copies present. Require each such contact, including those already present, to be bare in the final graph. It suffices to check the following on surviving copies.

1. Every requested pair has all common neighbours of its two copies in $P$ deleted.
2. No two incident requested edges have their opposite ends adjacent in $P-Z$, and the surviving request graph is triangle-free.

Indeed a triangle using a requested contact would have one, two or three requested edges. Thus no added edge lies in a triangle. In particular old bare edges stay bare, the graph stays four-clique-free, and safe selections project to safe selections of $H$ by monotonicity under the intermediate deletion.

In any safe output selection let $U$ denote its projection and $J$ the labels represented twice. The set $J$ is independent in $F$, avoids labels with a deleted representative, and is safe with the conflicts of $H$ frozen. It also avoids every pair of labels whose four representatives were unsafe together in $P$. If these tests force $|J|\le u$ (in particular if $\alpha(F)\le u$), the selection has size $|U|+|J|\le C-d$. Consequently
$$
                  \boxed{|S|-u\le \sigma+|Z|.}                     \tag{1}
$$
This test can mix original conflicts, earlier shore choices and newly installed contacts. The price counts a deleted vertex only once. The graph argument itself works in any host of cap $C$, giving an output of order $|H|+|S|-|Z|$ and cap $C-d$.

## 2. Distinct actual witnesses for disjoint requests

Fix $P$ as above on all the labels to be tested. Take any matching $\mathcal L$ of $t$ pairs in $S$ with
$$
                  t\le u,\qquad u+t\le |S|.
$$
Give a pair $xy$ the list
$$
  D_{xy}=
   \begin{cases}
   \varnothing &\text{if the four representatives are unsafe together in }P,\\
   N_P(x')\cap N_P(y') &\text{otherwise}.
   \end{cases}
$$
There is a system of distinct representatives for at least $t-\sigma$ of these lists.

**Proof.** For any $h$ pairs in the matching retain their $2h$ labels and $u-h$ arbitrary additional labels of $S$. Delete the other copies for free in the sense that we count only $u+h$ added vertices. The resulting induced installation still has safe projection. Now delete the union of the $h$ lists wherever present. The already incompatible pairs still cannot repeat together. Join the other surviving pairs on their copies. Being a matching, they need only the first contact test. Thus at most $u$ labels repeat and (1) gives
$$
                       \left|\bigcup D_{xy}\right|\ge h-\sigma.
$$
Hall's theorem with $\sigma$ common dummy choices proves the assertion. Crucially, lists are fixed before taking the submatching. This argument also allows any smaller lists obtained by restricting $P$ first to a common set of at least $u+t$ labels containing all endpoints.

For ordinary twins the list for a compatible pair consists of its actual common neighbours in $H$ with an extra occurrence for each such neighbour in $S$. Thus at least $\lceil(t-\sigma)/2\rceil$ distinct original vertices are needed when $t>\sigma$. If common neighbours are exterior to $S$ they must supply the full $t-\sigma$. For adjacent pairs these are actual triangle tips. For nonedges they are intermediate vertices of paths of length two. An omitted contact after a shore choice cannot be counted merely because it existed in $H$.

**Concentration consequence.** Suppose $|A|\ge u+\sigma+1$ and $u>\sigma$. Install on $A$. The graph of pairs with empty lists has matching number at most $\sigma$, so outside at most $2\sigma$ labels every pair has a witness. The surviving labels contain no frozen bare edge. Among them a disjoint packing of frozen triangles also costs one repetition each. More generally any disjoint collection of empty-list pairs and frozen triangles with $a$ pairs and $b$ triangles satisfies
$$
                 a+b\le\sigma
       \quad\text{if }a+2b\le u,\quad u+a+b\le |A|.
$$
Use the same filling argument with no paid deletion, adding contacts only for compatible empty-list pairs. In particular when $u\ge2(\sigma+1)$, removing the vertices of a maximal such packing leaves a set of size at least $|A|-3\sigma$ which is safe in $H$ and has nonempty lists for every pair. If that size is at least $u$, then $|A|\le C-p(u)+3\sigma$. In the eligible case this gives a linear ceiling near saturation even when $M(r)$ is much larger.

**Exact loss when there is room to localize a cover.** On $A$ form a hypergraph of frozen bare edges and triangles, all pairs whose four representatives are unsafe in $P$, and any one matching of additional empty-list pairs. If
$$
          |A|\ge u+\sigma+1\ge 3\binom{\sigma+3}{3},
$$
one can hit this whole hypergraph by at most $\sigma$ labels. In particular $|A|\le C-p(u)+\sigma$. The cover may depend on the matching.

Otherwise take an inclusion-minimal edge family with cover number above $\sigma$. For every edge $e$ there is a set $D_e$ of at most $\sigma$ vertices hitting the other edges and disjoint from $e$. In a uniformly random ordering the event that $e$ precedes $D_e$ has probability at least $1/\binom{\sigma+3}{3}$. Two such events cannot coexist by the two cross intersections. Thus the family uses at most $3\binom{\sigma+3}{3}$ vertices. Fill its support to $u+\sigma+1$ labels. Keep these copies and add the matching contacts where both labels remain. No repeat set can exceed $u$, since its complement in the filled set must cover the family. This contradicts (1). After removing a cover the remaining labels are safe in $H$ and number at least $u$, giving the stated bound.

## 3. The remaining bill controls a simultaneous selection

In (1) take $d=0$ and let $K=k+|Z|-|S|$. This is the **net** missing order. Write $P_*$ for the output. If $M(b)+b>K$ and the size and comparison hypotheses of [PaidUnions, Section 1](PaidUnions.md#1-a-depth-chosen-independently-of-the-opening) hold, then for any permitted sets $B_i$ safe in $P_*$ there is one projected safe $U$ in $H$ and one repeat set $J$ satisfying all the tests of Section 1 with
$$
  p(|U\cap A|)\le C-|U|<b+|J|,
  \qquad |U\cup \pi B_i|+|S\cap(U\cup\pi B_i)|>C+t_i\quad\text{for all }i.
$$
Here $\pi$ projects to the old labels. More precisely, the same actual selection $T$ over $U$ has
$$
           |B_i-T|> C-|U|-|J|+t_i .                               \tag{2}
$$
Indeed the supply and assignment proof there works directly on $P_*$ of order $n-K=\Omega(C^2/\log C)$ and cap at most $C$. Take no preliminary deletion in that host, and reserve $\max(0,K-M(b)+1)$ labels. All counts use the host degree bound and order. An excess-free installation would beat $n$. Thus $|T|>C-b$ and $|B_i\cup T|>C+t_i$, proving (2) by $|T|=|U|+|J|$. Projection of the union costs at most one occurrence per doubled label in it. More sharply, if $B_i$ consists only of surviving originals, then
$$
              |U\cup B_i|+\alpha(F[S\cap U])>C+t_i
$$
since all copies in that union come from $T$ and their labels are independent in $F$. This allows a label present only by its copy in $T$ to meet its original in $B_i$.

## 4. A shared point defeating separate distance tests

Here is a finite control for every $r\ge2$. Set $k=r$. The pool $A$ consists of $r$ disjoint edges $xy$, hence has intrinsic rank $r$. Add one point $w$ adjacent to all of $A$. For each ordered mate pair $(x,y)$ use three fresh vertices $a,b,c$, add the path $w,a,b,c,y$ and join $x$ to $a,b,c$. In the link of $x$ this closes the five-cycle $y,w,a,b,c,y$. The reverse path contributes a pendant neighbour at $y$ in this link. Give every auxiliary point (including $w$) a private leaf. Let $D$ count auxiliary points before adding leaves.

Finally put a complete bipartite graph between banks $L,R$ of sizes $4r,r$. Assign two private points of $L$ to each pool vertex and join it to those two points. There are no other edges. This is four-clique-free. Outside the banks and leaves every triangle meets $A$, and each pool link is triangle-free. All skeleton edges before adding leaves and banks have tips. The leaf and bank contacts are bare.

For a prescribed subset of $j$ pool points the largest safe selection containing exactly those points of $A$ has size
$$
              D+j+\max(4r-2j,r).
$$
The leaves attain the auxiliary bound, the entire allowed bank can be used, and all pool edges have exterior tips. Thus $C=D+4r$, the exact nondecreasing minimum deficit for at least $q$ pool points is $\min(q,r)$, and $|A|=2r\le M(r)$. Full twins on any $r+1$ labels fail since all pool points, all leaves and $R$ already give deficit $r$. The one-point shore rules cannot change this. At each pool label every nontrivial link edge is in the component containing the odd cycle, and isolates are compulsory. Successive full copies just blow up the links.

Pair each first endpoint with the second endpoint of the next pool edge cyclically. Each pair has **exactly one** common neighbour, $w$, even after doubling all pool labels. So merely checking distance two finds no available pair. Delete $w$ once and join the requested copies. This forces at most $r$ repeats. The gain over the bill is $2r-1-k=r-1>0$. The control lies below first-failure order. It separates the operations and does not assert a graph at Ramsey order.

[Finite checks](common_witnesses.py) test the construction and the repeat bound. The remaining obstruction is simultaneous capacity for distinct tips or intermediate vertices, potentially in many different shore installations. Neither infeasibility of those systems in every first failure nor universal descent has been proved.
