# Keeping whole links and forcing simultaneous four-step paths

After **any** common deletion take centres at mutual distance
at least four in what remains. One output forces almost all
pairs of many blocked centres to have actual length-four paths
through the selected blocker points. If those paths are absent
we get a smaller-cap graph. In particular a distance-five
packing of size $r$ costs almost the full $r$-rank jump when
$r^3\gg C\log^4 C$.

We keep all surviving link vertices, including bare neighbours.
There is no private-pivot or bipartite-link hypothesis. The
change from [ColourMatchings](ColourMatchings.md) is to allow
interactions on **all** centre pairs. We exclude triangles and
colliding choices at individual colours, while requiring a
contact in every sufficiently rich tuple of actual points.
The obstruction concerns one selection of the resulting graph.

## 1. The physical test

Use one four-clique-free graph $G$ of safe cap $C\ge1$.
Safety excludes triangles and bare edges (edges without a tip).
Delete $Y$ and take $r\ge1$ centres $A$ at mutual distance
at least four in $G-Y$, allowing infinite distance. These are
independent also in $G$, so $r\le C$. Write $H=G-(Y\cup A)$
and $L_i=N_G(i)\cap V(H)$ for $i\in A$.

The links are disjoint and mutually anticomplete. Their union
is safe in $G$ because each link is triangle-free and its edges
have the original centre as tip. In particular their total
order is at most $C$. Properly colour each link using $k_i$
nonempty classes (zero if empty). Put
$$
 N=\sum_i k_i,\qquad D_{ij}=\max(1,\sqrt N,k_i,k_j).
$$
Call $x\in L_i,y\in L_j$ eligible for $i\ne j$ if they have
no common neighbour in $H$. They are already nonadjacent.

**Simultaneous construction.** Fix $1\le s\le r$. There is
one graph $H^+$ obtained by adding only jointly bare edges
to $H$ such that for **every** safe selection and every tuple
of its points $x_i\in L_i$ from $s$ distinct links,
$$
       \sum_{i<j:\ x_ix_j\ {\rm eligible}} \frac1{D_{ij}}
                       < 256(s+1)\log(4C).                        \tag{1}
$$
One can use the same installation for all $s$. All logs are
natural. The assertion includes choices of either endpoint
of a selected blocker pair, independently at each link.

An actual blocker at $i$ is a selected originally bare neighbour
or two selected adjacent points in $L_i$. If a selection has
at most $s-1$ blocked centres, it returns at least $d=r-s+1$
original points simultaneously. Indeed it was safe in $G$ and
the centres are independent. Consequently either $H^+$ has
cap at most $C-d$, or there is a single safe selection of size
at least $C-d+1$ with at least $s$ blocked centres obeying (1).

At maximum order $n=L(C)>M(C)$ at a least failure, with $M$
the triangle-free Ramsey order, the latter is forced whenever
$$
                 |Y|+r<n-M(C-d).                                \tag{2}
$$
In this selection choose any $s$ blocked centres and one
blocker at each. The total $1/D_{ij}$ weight of centre pairs
for which **even one** cross pair of their blocker points lacks
a common neighbour in $H$ is less than $1024(s+1)\log(4C)$.
To see this sample one endpoint per blocker independently.
Each offending pair is counted with probability at least $1/4$.
All other pairs have a path $i,x_i,z,x_j,j$ in $G-Y$ for
**every** such choice. The middle points may repeat or be
selected. We do not infer disjoint paths.

## 2. Proof of the construction

A cell is a pair of colour classes from distinct links.
Independently take each cell on links $i,j$ with probability
$p_e=1/(32D_{ij})$. A taken cell adds **only eligible pairs**
between its classes. Exclude these bad events:

* two taken cells share a class and go to different classes
  of the same other link,
* three taken cells form a triangle on classes,
* a tuple as in (1), drawn from all link points before testing
  safety, violates the weight bound and has no taken cell
  on its eligible pairs.

With the first two events excluded, all installed contacts
are bare. One addition in a triangle is impossible by eligibility.
Two additions would reach adjacent old points in the same link,
which must have different colours. Three would give a cell
triangle. Thus the output remains four-clique-free and no old
bare edge acquires a tip. For each tuple the cells on eligible
pairs are distinct. Excluding its last event enforces (1).

Here are the probability details. Give a collision or triangle
event weight twice its probability. A tuple event using cells
$F$ gets weight $\exp(-\sum_{e\in F}p_e/2)$. Join events
sharing a variable. For every cell $e$ the total weight of
events using it is at most $p_e/4$. Indeed:

* There are at most $k_i+k_j$ collisions, each of weight
  $2p_e^2$ since the other cell is on the same links. Their
  sum is at most $p_e/8$.
* There are at most $N$ triangles, each of weight at most
  $2p_e/(32^2 N)$. If there is a cell then $N>0$.
* Even summing all tuple weights over all sizes costs at most
  $\sum_{s\ge1} C^s(4C)^{-4(s+1)}<1/(256C)\le p_e/8$.
  For the combined bound one can use $1/(512C)\le p_e/16$
  here, immediate from the same geometric sum and $D_{ij}\le C$.

All weights are below $1/2$. Thus the product of one minus
the neighbouring weights for an event on $F$ is at least
$\exp(-\sum_{e\in F}p_e/2)$. For a tuple the event probability
is at most $\exp(-\sum_{e\in F}p_e)$. For either small event
the product is above $1/2$ since $|F|\le3$. In each case the
event probability is at most its weight times the product.

For completeness, under this criterion each event conditioned
on avoidance of any other sublist has probability at most its
weight. Induct on sublist length, dropping neighbours from
the numerator, using independence of the remaining variables
and bounding the denominator by successive conditional avoidance
of the neighbours. The shorter conditional bounds give the
product just used. Multiplying conditional avoidance over the
whole list proves positive probability of the installation.

## 3. A rank drop for every distance-five packing

If the distances in $G-Y$ are at least five, all pairs across
links are eligible. Define
$$
 D_*=\max(1,\sqrt N),\qquad
 B=\left\lceil 8+8192 D_*\log(4C)
                     +(32768\sqrt C\log(4C))^{2/3}\right\rceil .
$$
There is an output of order $|G|-|Y|-r$ and cap at most
$C-(r-B)_+$ for an elementary choice of palettes.

Indeed a triangle-free link of order $l$ uses at most
$3\sqrt l$ colours. Repeatedly take a neighbourhood when
maximum degree is at least $\sqrt l$ for the current order,
otherwise greedily take an independent set of size at least
$l/(\lfloor\sqrt l\rfloor+1)$ (or use the sharper
$l/(\Delta+1)$). In fact an independent set of size at least
$2\sqrt l/3$ always exists: for maximum degree $\Delta$
take the larger of $\Delta,l/(\Delta+1)$, which suffices for
$l\ge4$, and check smaller orders directly. The square root
of the order falls by at least $1/3$ per step.

Hence $N\le3\sqrt{Cr}$ and $\sum k_i^2\le9C$. If $s>B$
centres were blocked, at least $s/2$ of them would have
$k_i\le\sqrt{18C/s}$. Use (1) on just these $t\ge s/2$
centres. It implies
$$
   \binom t2 < 256(t+1)\log(4C)\max(D_*,\sqrt{18C/s}).
$$
For $t\ge4$, $\binom t2/(t+1)\ge t/4$. Thus
$s<2048\log(4C)\max(D_*,\sqrt{18C/s})$, contradicting $s>B$.
All remaining centres return. At first failure this proves
$$
             |Y|+r\ge n-M(C-r+B)\qquad(r>B).                     \tag{3}
$$
No individual jump estimate or equality of extremizers enters.
When $r^3/(C\log^4(4C))\to\infty$, $B=o(r)$, and
$M(r-B)\le |Y|+r$ by disjoint union. In particular if
$b_Y=\min\{j:M(j)>|Y|+r\}$, then $r<B+b_Y$.
We can even separate the physical deletion from the packing
size. Write $u(j)=\min\{i:M(i)>j\}$. Disjoint union gives
$M(u(|Y|)+u(r))>|Y|+r$, so
$$
                  r<B+u(|Y|)+u(r).
$$
As $u(r)=o(r)$ by [ReturnSlots §2](ReturnSlots.md), in the
same large-packing regime $u(|Y|)\ge(1-o(1))r$.
The asymptotic concerns the **rank** returned. It does not
replace a Ramsey jump by a smooth approximation.

The remaining case includes dense short paths where even
individual blocker endpoints share many neighbours. Neither
a suitably cheap separating deletion nor a contradiction in
that case is proved. [Checks](palette_recovery.py) test the
physical installation and probability bounds on small controls.
