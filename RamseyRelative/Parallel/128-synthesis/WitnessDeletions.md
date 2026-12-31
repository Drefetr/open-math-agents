# Distinct outside witnesses or separated excesses in one graph

A single point outside a replacement excess can account for many lost edges in [ConcentratedReplacement](ConcentratedReplacement.md). We can now spend such a point **once**, delete only outside points, and restore many conflicts simultaneously inside the excess. The price of repeatedly using this escape is a large family of separated excesses, all intrinsically safe in a single initial installation. The later competition witnesses are recorded at their actual stages.

## 1. Statement

Use the same maximum-order graph $G$ at the least failing cap $C$, and the partition $N,T,X$ with
$$
 S\text{ originally safe},\quad S\cap N=\varnothing,\quad |S\cap T|\le h
                \quad\Longrightarrow\quad |S|\le C-D-1.             \tag{1}
$$
Original conflicts are bare edges and triangles of $G$. Use any triangle-free $F$ on $T$ with $\alpha(F)\le h$. Fix
$$
 c=C-d,\qquad g=D+2-d,\qquad b=|T|+|X|-M(c)>0
$$
with $1\le d\le D+1\le C$. The budget $b$ counts the deletions needed before smaller-cap comparison ceases to guarantee a safe $(c+1)$-set. The failed-column parameters are given in [the previous note, Section 1](ConcentratedReplacement.md#1-the-opening-and-the-margin).

Start with $F$. Greedily install **whole original conflicts** on $T\cup X$ in any order, adding all edges of a conflict together whenever every template edge stays bare. Call this graph $H_0$. In particular we may omit edges of $G[X]$ that belonged only to unavailable triangles. All edges outside the template are original. Any triangle is original and no four-clique is possible. Every bare edge of $H_0$ is either a template edge or originally bare, since every other installed edge came with its entire triangle. This initialization will allow genuine intrinsic safety in $H_0$ throughout.

In a current installation $H$ on a remaining vertex set, take an intrinsically safe $W$ of size $c+1$. A record consists of a missing original edge $ab$ of an original conflict inside $W$ and a point $z\in T-W$ still present, such that $az,bz$ are in $H$ and at least one is a template edge. Thus restoring $ab$ would spoil a bare template edge. Count disjointness on **all three** points.

For any integer $q\ge1$ with $2q<g$, at least one of the following holds.

* At some stage with fewer than $b$ deletions, one $W$ has at least $q+1$ vertex-disjoint records. Thus the outside points, both ends of all the losses and the template spokes are simultaneously distinct.
* In the fixed $H_0$ there are at least $\lceil b/q\rceil$ intrinsically safe sets $W_i$ of size $c+1$ with
$$
              |W_i-W_j|\ge g-2q\qquad(i\ne j).                      \tag{2}
$$
  Moreover there are disjoint nonempty sets $Z_i\subseteq T-W_i$ of size at most $q$, with $W_j\cap Z_i=\varnothing$ for $j>i$, and $\sum_i|Z_i|\ge b$. For each $i$ at least $g-2q$ distinct points of $W_i$ see $Z_i$ in $F$. At least $g-2q$ different original edges inside $W_i$ are restored at that step. These restored edge lists are disjoint across steps.

The second conclusion is stronger than a list of unrelated failed installations. For instance, if $P$ is the maximum size of a family in $H_0$ satisfying (2) and the size and safety conditions, it requires
$$
 \boxed{\quad
 \left\lceil b/q\right\rceil
 \ \le\ \min\left(P,\frac{e(F)}{g-2q},
       \frac{|E(G[T\cup X])-E(H_0)|}{g-2q}\right).\quad}             \tag{3}
$$
The template edge count can be restricted to edges incident to some set of at most $b+q-1$ labels. There is no claim that a large packing of records itself proves descent.

## 2. One deletion and restoration

At the first step use $H_0$. In later steps maintain all surviving edges and saturate by adding individual original edges while keeping template edges bare. With fewer than $b$ points deleted, the order exceeds $M(c)$, so smaller-cap comparison supplies $W$. As $F$ stays bare, $|W\cap T|\le h$. By (1) the transversal number of original conflicts in $W$ is at least $g$.

Each original conflict inside $W$ has a record. It cannot be completely installed by safety. Initially the whole conflict was rejected, and the triangle spoiling bareness still blocks it. Such a triangle uses just one missing edge of the conflict since two would put all its vertices inside $W$, impossible for a triangle using a template edge. The third point is outside $W$ and belongs to $T$ because it is incident to that template edge. At subsequent stages individual saturation gives the same conclusion.

Take any maximal disjoint family of records. If its size $s$ is at most $q$, write $A$ for its $2s$ ends in $W$ and $Z$ for its $s$ outside points. We have $s\ge1$. Delete just $Z$. All original conflicts inside $W-A$ can now be installed together. Indeed a new triangle spoiling bareness would again use only one added edge and would have given a record disjoint from the family. There is no interaction between the new edges that can spoil bareness, since their endpoints all lie in $W$.

For each original conflict in $W-A$, pick a record from before the deletion. Its outside point necessarily lies in $Z$. Pick an endpoint of its missing edge joined to that outside point by a template edge. These chosen endpoints hit every conflict in $W-A$, so at least $g-2s$ distinct endpoints are needed. The selected missing edges themselves number at least $g-2s$ too, by taking one fixed endpoint per distinct missing edge as a cover. All these edges have now been restored. They remain installed until an endpoint disappears. The template edges to $Z$ disappear immediately, so neither charge repeats in subsequent steps.

## 3. Why the sets coexist

Later safe sets avoid every fully restored conflict whose vertices are still present. Original bare edges, once restored, never acquire a tip. All triangles avoiding template edges are original. Consequently for $j>i$, the set
$$
                    A_i\cup(W_i-W_j)
$$
hits all original conflicts in $W_i$, including those with a point deleted in the meantime. This proves (2), even with $g-2|Z_i|$ on its right.

All $W_j$ are intrinsically safe in $H_0$. A triangle of $H_0$ inside $W_j$ would still be there. A bare edge of $H_0$ inside it would still be bare by initialization. This last step could fail for arbitrary initial individual saturation, since an originally marked edge that starts bare can later acquire a tip. No equality of the safe ranks of the installations is used.

Repeat until the first large record family or until deletions reach $b$. Small steps spend at most $q$ points each, proving the statement. More precisely, any sequence of small steps of sizes $s_i$ restoring the indicated conflicts costs at least $\sum_i(g-2s_i)$ edges of **each** kind in (3). The same proof allows a cover of the records by arbitrary inside and outside points $A,Z$, with $g-|A|$ replacing $g-2s$ and only $|Z|$ paid. Require $|A|<g$, so $Z$ cannot be empty.

## 4. An unconditional packing across successive excesses

There is a second policy with no threshold $q$. At each step delete **all three vertices** of every record in the maximal disjoint family. Restore the conflicts on $W-A$ exactly as above. This works regardless of $2s$ since the transversal argument is needed only for the quantitative edge charge. Stop when the number deleted reaches $b$. Then
$$
        \sum_i s_i\ge\lceil b/3\rceil,\qquad
        |W_i-W_j|\ge g\quad(i\ne j).                                  \tag{4}
$$
All records are now vertex-disjoint even between steps. Indeed all their points leave immediately. Every later $W_j$ avoids $A_i$ as well, giving the full distance. There are at least $\lceil b/3\rceil$ disjoint triples in the single graph $G\cup F$ on $T\cup X$, each using a template spoke and a missing original edge from an actual conflict in its own $W_i$. The third edge is either a template edge or an original contact retained at its stage. In particular the template spokes form a matching. The graphs at different stages need not retain all these third edges simultaneously.

In fact $W_i\cap W_j$ is **originally safe**. Any original conflict in the intersection would have survived the paid deletion and been restored at step $i$, contradicting later safety. Thus no original conflict is used in two sets, even if they overlap in many vertices. Each set contains at least $\lceil g/3\rceil$ vertex-disjoint original conflicts by a maximal packing. In counting possible families one can charge these without repetition.

Writing $P_g$ for the maximum size of a family of intrinsically safe $(c+1)$-sets in $H_0$ with originally safe pairwise intersections, some **single** excess along this policy has at least $\lceil b/(3P_g)\rceil$ disjoint records. This converts any upper bound on the separated family into a lower bound on simultaneous distinct outside points. It also yields a smaller-cap test if the available triples over all initial excesses have packing number below $\lceil b/3\rceil$, even allowing either type of third edge anywhere in $G\cup F$.

## 5. Scale and remaining obstruction

For the failed-column application with $D=\Omega(C)$, $|N|\le2(C+1)$ and the linear pool scale, take $d=\lfloor D/2\rfloor$. Then $g=\Theta(C)$ and $b=\Omega(n)$ by $n>M(C)\ge M(C-d)+M(d)$ and Ramsey growth. The template exists for sufficiently small fixed column density as in the previous note. For every $1\le q=o(C)$, avoiding more than $q$ disjoint records forces $\Omega(n/q)$ sets separated by linear distance **in the same graph**. Since each meets $T$ at least $g$ times, some label occurs in $\Omega(C/q)$ of these sets, while no charged edge repeats. With $q$ fixed, the two lists of charged edges both have order $\Omega(nC)$.

The reduction still needs to exclude either a simultaneous large family of outside witnesses or the repeated restoration structure. Neither the order bound nor the elementary packing estimate rules both out. [Finite controls](witness_deletions.py) test the restoration step, common safety, and the failure of arbitrary initial saturation.
