# Extensions on an unchanged side and the cost of changing site edges

Let $H$ be a finite triangle-free graph of order $N$ with
$\alpha(H)\le C$. Sections 1–3 keep $H$ induced. Sections 4–5 keep the
signed exterior and both original anchor rows. A gain
of at least $d$ vertices pays a debt of $d$ by restricting the new
vertices. Only one terminal sign needs to succeed. The proofs use
ordinary independent sets in the output graph.

## 1. Disjoint paths starting at leaves

**Theorem.** If $H$ contains $k$ vertex-disjoint paths
$p_i,r_i,a_i$ with $p_i$ of degree one, it admits an induced
extension by $k$ vertices with the same independence number.
Edges between different paths are allowed.

For each $i$ adjoin a vertex $z_i$ with old neighbourhood
$$
            \{p_i\}\cup (N_H(a_i)-\{r_i\}).
$$
Join $z_i,z_j$ exactly when $a_i,a_j$ are adjacent. Each old
neighbourhood is independent by triangle-freeness and the leaf
condition. For adjacent $z_i,z_j$ the two old neighbourhoods
are disjoint for the same reasons. The graph on the new vertices
is an induced copy of the one on the $a_i$, so there is no triangle.

Given any independent set, let $S$ index its selected $z_i$ and
let $R\subseteq S$ index the corresponding selected $r_i$. Remove
these $|S|+|R|$ vertices. Insert all $p_i$ for $i\in S$ and all
$a_i$ for $i\in R$. Each $p_i$ was absent and its sole neighbour
is now absent. Each inserted $a_i$ was absent because $r_i$ was
present, and its remaining neighbours were excluded by $z_i$.
The inserted $a_i$ are pairwise nonadjacent by the new edges.
Thus the old graph has an independent set of equal size. The
reverse inequality follows by containment.

For disjoint alternating boundaries with $p_i$ a leaf on the
chosen side, use the root as $r_i$ and either retained spoke
endpoint as $a_i$. Each block is the copy construction of
[06 §4](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/README.md#4-keep-all-six-old-sites-in-the-planted-family).
The cross edges above establish simultaneous compatibility.
A unique bare contact at the root does **not** imply that its
bare neighbour is a leaf.

## 2. Simultaneous copies of an arbitrary set

For nonnegative integers $d_x$ replace each vertex $x$ by an
independent class consisting of itself and $d_x$ further copies.
Join classes completely on the old edges and leave all other pairs
of classes nonadjacent. A triangle would project to an old triangle.
The independence number is exactly
$$
 \max_{I\text{ independent in }H}\left(|I|+\sum_{x\in I} d_x\right).
$$
Projection gives the upper bound and taking every copy gives equality.
The vertices receiving copies may be adjacent.

**Six-copy lemma.** Fix $S\subseteq V(H)$. Suppose for every
independent $I$ with $|I|>C/7$ and $a=|I\cap S|>0$ one has
$$
                          |I|\le C+2-8a .
$$
Then one can add six copies of **each** member of $S$, gaining
$6|S|$ at cap $C$. Indeed $|I|+6a\le7|I|$ handles the small sets.
When $a=0$ use the original cap. Otherwise the hypothesis gives
$|I|+6a\le C+2-2a\le C$.

For the alternating root, take $S$ in the exterior $P$. If the six
boundary vertices induce a graph of independence at most three and
every independent exterior trace of size above $C/7-3$ meeting $S$
in $a>0$ points has size at most $b-8a$ with $b=C-1$,
adding back the boundary gives the required $C+2-8a$. As in
[07 §3](https://github.com/Drefetr/open-math-agents/blob/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked/README.md#3-three-representatives-even-after-dense-additions),
the exterior estimate persists under adding edges to that signed
exterior. One still needs the resulting old graph to be triangle-free
and capped, with the same boundary occupancy bound. In a live
construction with $d$ disjoint seeds, if one surviving representative
per seed satisfies the joint estimate, the gain is $6d$ including
the full debt. A bound only for maxima or for one representative at
a time would not establish this conclusion.

## 3. Unrestricted extension in the matching example

On the hosts of
[08 §§4–5](https://github.com/Drefetr/open-math-agents/blob/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch/README.md),
§1 already gives $N+d$ because the $d$ leaves survive. In fact
**$N+L$** is available, where $L\ge d$ counts the unreserved labels.
Add $L$ mutually independent vertices, one with neighbourhood $M_\ell$
for each label $\ell$. These two neutrals are nonadjacent. This
prescription is common to both signs after every stated live route.

In an independent set containing neutrals of just one shore, every
selected new vertex costs a distinct missing indexed neutral of that
shore. These losses in (3) of 08 are disjoint from the indices
reserved for paying link vertices. The original count therefore gives
the same cap. With both or neither neutral shores represented, the
old exterior contributes at most $64d+s+2$, the old boundaries at
most $5d$, and the new vertices at most $L$. This is at most
$C=75d+s+L$. The sharp cost $C+a-\nu$ in 08 concerns a different
requirement, replacing $a$ blocks using prescribed menus of rows.
It does not bound an unrestricted induced extension.

## 4. One deleted site edge releases the anchors' budget

Keep the exterior $J$ on $P$ and the two original rows $X,X'$ at
$x,z$ from [Host](Host.md). They each hit all tops and jointly
hit all near sets. Here top, near and lower mean independent sets
of $J$ of sizes $C-1,C-2,C-3$, respectively, on the whole exterior.
Change only the indicated edges of the labelled graph
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. The other five rows are free.

**One edit.** Delete $xv$. It suffices to have disjoint independent
sets $V,K$ in $J$ satisfying the following.

* $V$ avoids $X'$ and meets every top and near set.
* $K$ meets all three ranks.

Give $v$ row $V$, set $U=W=K$ and $Y=T=\varnothing$. The only
site edges with two nonempty rows are among $zv,uv,vw$, so these
rows give a triangle-free graph. The matching $xy,zv,wt$ limits
independent site sets to four. Any such set using $u$ or $w$
passes the cap by the three hits of $K$. On the remaining sites
the independent pairs are $xz,xt,zt,xv,yv,vt$, each covered at
the top by an anchor or $V$. The independent triples $xzt,xvt$
are covered at the near rank by the shore condition and $V$
respectively. Singles and the empty set pass by $\alpha(J)\le C-1$.
This gives order $N+1$ at cap $C$.

**Two edits and site independence three.** If $K$ also avoids
$X$, insert $xu$ after deleting $xv$. This creates no triangle
since $x$ had only $y$ as site neighbour and $yu$ is absent.
The resulting graph has site independence three. Indeed the only
independent four-set after the first edit is $xzuw$. To see this,
$y$ excludes $x,z,t$, leaving at most two of $u,v,w$, while $v$
excludes $z,u,w$, leaving at most two of $x,y,t$.
With $y,v$ absent the only way to take four uses $x,z,u,w$.
The second edit destroys this set and leaves $xzt$. Thus it
suffices here for $K$ to meet just tops and near sets.

**Sharpness on both new host families.** On either orientation of
either sign in [Host](Host.md) and [Hybrid](Hybrid.md), use two
whole units per old class in $V$ and three further units per old
class in $K$. Use ordinary labels in bulk classes and fillers
without link contacts in target classes. In the chosen shore's
path class take leaf blocks of the type attached to $x$ for $V$
and to $z$ for $K$. On the other shore use either type.
The greedy unit choice and dominant-class loss bounds in those
proofs apply unchanged. Each pool still has $\Omega_k(n)$ choices,
and the previous $O_k(h^2)$ choices exclude $O_k(h^5)=o(n)$
through added edges. No prescribed edges join the candidate units.
Thus the two rows satisfy all hypotheses, including $K\cap X=\varnothing$.
Extra classes of the live lift need no representatives because
they cannot dominate the three ranks.

With both anchors kept, the unmodified graph fails by the respective
obstruction proofs. The exact minimum number of site-edge edits is
therefore **one**, even when the unmodified graph needs $k+1$
anchor losses. If the site graph must have independence three,
the exact minimum is **two**. Every nonedge of the original site
graph has a common site neighbour, so adding an edge alone creates
a triangle. A deletion alone preserves the original independent four.

## 5. An exact test after removing xv with two empty rows

Keep $X,X'$ with their original top and near guarantees. Use
$Y=T=\varnothing$. Allow $U,W$ to differ. With $xv$ removed the
following conditions are necessary and sufficient in this subclass.

1. $U,V,W$ are independent top transversals. $V$ misses
   $X'\cup U\cup W$.
2. $X\cup V$ and $U\cup W$ each hit every near set.
3. $U\cup W$ hits every lower trace missing $X\cup X'$.

For necessity use triangle-freeness, the pairs $yu,yv,yw$, the
triples $xvt,yuw$ and the four-set $xzuw$. For sufficiency the
only sites with empty prescribed rows $y,t$ are adjacent, so
every independent pair is covered. The other triples are
$xzu,xzw,xzt,xuw,zuw$. The first three use the anchors, the last
two use $U\cup W$. The four-set is unique by §4. With $xu$ also
inserted, replace condition 3 by $X\cap U=\varnothing$. No
other test is needed, since the witnesses for 1 and 2 still exist.

For a direct connection to 05, suppose the link rows are $X,X'$
and $D,D'$ with retained edges $XD',X'D$ (using row names for
vertices). Suppose $D,D'$ are disjoint and both **missing** pairs
$X\cup D,X'\cup D'$ hit all near sets. Take $V=D,U=D',W=X'$.
The two-edit graph works with both original anchors and site
independence three. With just the deletion the very same rows work
**if and only if** $D'$ hits every lower trace outside $X\cup X'$.
This last demand cannot be dropped from this assignment on the
strength of the two upper tests alone without an additional proof.

## Controls

Run from the repository root with Python 3.10+ and assertions enabled.

~~~sh
python3 -B RamseyRelative/Parallel/12-synthesis/batches.py
~~~

The site checks test every single edge toggle and all allowable
trace-hit patterns against every independent site set in the two
constructions of §4. They also compare the reduced tests in §5 with
all site masks at each rank. The script also checks all triangle-free labelled
graphs through order six
starting at three, all single and disjoint paired leaf paths there,
and all possible edges between three specified disjoint paths on nine
vertices with the leaf conditions. It checks all copy supports on
orders three through five against a direct independence recursion.
The final two cases put six or seven leaves on each endpoint of an
edge and copy both endpoints six times. They straddle the cap at the
original independence number. These controls check the abstract
extensions. Host existence rests on separate mathematical arguments.

~~~text
distinct-row rank patterns=64
site-edits=1 rank=4 masks=29 trace-tests=348
distinct-row rank patterns=64
site-edits=2 rank=3 masks=25 trace-tests=500
n=3 triangle-free=7 single=6 double=0 clone-tests=56
n=4 triangle-free=41 single=72 double=0 clone-tests=656
n=5 triangle-free=388 single=960 double=0 clone-tests=12416
n=6 triangle-free=5789 single=16920 double=2520 clone-tests=0
n=9 fixed triples with all admissible cross edges=283
adjacent centres leaves-each=6 before=12 after=13
adjacent centres leaves-each=7 before=14 after=14
~~~
