# Degree-two folds as a Ramsey-relative repair

The suggested fold works, including its exact five-cycle criterion.
On a critical graph the whole fold count can be read from the **original
odd cycles**. Saving the released independence budget for one larger
merge can pay strictly more than one vertex per fold. Even vertices
on pentagons can pay for a repair in groups.

The full comparison for arbitrary noncolourable hosts is still open.
A useful distinction here is between a blocked graph, which has no
extension by a single new star with fixed old edges, and a graph for
which there is **no** triangle-free comparison of order one larger
at the same cap. The latter is a much stronger condition.

## 1. The fold and the path

Take a finite simple triangle-free $H$ with a vertex $v$ of degree two
and distinct neighbours $x,y$. They are nonadjacent. On
$R=V(H)\setminus\{x,v,y\}$ keep the induced graph, adjoining $z$
with neighbours $(N_H(x)\cup N_H(y))\cap R$. Call this $H'$.
This is the standard degree-two reduction for independent sets,
also described in [the folding literature](https://www.amp.i.kyoto-u.ac.jp/tecrep/ps_file/2012/2012-002.pdf).

$$
       |H'|=|H|-2,\qquad
       \alpha(H')=\alpha(H)-1,\qquad
       H'\text{ triangle-free}\ \Longleftrightarrow\
       v\text{ belongs to no five-cycle of }H .
$$

For an independent set of $H'$ replace $z$, if present, by $x,y$.
If absent, add $v$. This always gains one in $H$. In the reverse
direction keep the exterior trace and use $z$ exactly when both $x,y$
occur. Any old independent set loses at most one by projection. This
proves the independence identity even if the fold creates a triangle.

A new triangle must use $z$. Its two other vertices cannot both
neighbour $x$ or both neighbour $y$ in $H$. Thus the remaining edge
joins some $a\in N_H(x)\cap R$ to $b\in N_H(y)\cap R$, giving the
five-cycle $v,x,a,b,y,v$. Conversely that cycle produces the triangle.

For the path $x,a,b,y$ with internal degrees two, fold $a$ and label
the merged vertex $x$. This is precisely suppression of $a,b$ and
insertion of $xy$, retaining $xy$ if already present. The only
possible new triangle comes from a common remaining neighbour of
$x,y$. This proves the path assertion as a special case, including a
four-cycle where the endpoint edge was already present.

## 2. Recovery at the original cap

For a single admissible fold take any vertex $w$ of $H'$ and a fresh
edge $ij$. Add $wi$ and a third fresh vertex adjacent to $j$ and all
of $N_{H'}(w)$. This is the one-anchor case of
[Xu, Xie and Radziszowski, Construction 1](https://www.cs.rit.edu/~spr/PUBL/paper45.pdf).
It is triangle-free. An independent set using the third vertex can
replace it by an unused member of $\{w,i\}$ in the original disjoint
union, because $wi$ was added and the old neighbourhoods of both
are avoided. This proves an upper bound of $\alpha(H')+1$.
A maximum of $H'$ together with $j$ attains that bound.

After $t$ successive folds the order is $N-2t$ and the independence
number is $\alpha(H)-t$. The graph still has a vertex. Gluing $t$
edges successively therefore yields order $N+t$ at exact independence
$\alpha(H)$. In particular at debt $d=k+1$ one may stop once $t\ge d$.

There are stronger ways to use these operations.

* [Credit.md](Credit.md) pools the released cap. If $f$ folds and $p$
  closed-neighbourhood removals at degree at most two are made,
  $t=f+p$ and $2t\le C$, the gain is at least
  $f+\sum_{0\le j<t}\operatorname{popcount}(j)$. This applies to
  any such sequence, with no criticality assumption.
* [Chains.md](Chains.md) gives the exact maximum number of folds
  on an independence-critical side, meaning that deleting any edge
  raises its independence number. It also gives the exact mixed cost
  for a prescribed independent set of centres. The maximum over folds
  alone is
  $$
     \max\{|S|:S\text{ independent among the original degree-two vertices},
      \quad 2|S\cap Z|\le |Z|-5\ \text{for every odd cycle }Z\}.
  $$
  In particular a seven-cycle pays at most one fold. A dynamic fold
  at a merged vertex does not evade the formula. [plan.py](plan.py)
  constructs a longest sequence using shortest-path tests on a parity
  double cover. It has no dependency on a numerical Ramsey table.
* In a graph which is both blocked and critical, each degree-two
  vertex is on a five- or seven-cycle. On arbitrary critical graphs,
  a greedy first move can lose a fold, as a twelve-vertex example
  demonstrates. That example is not blocked.

## 3. Structural consequences at debt one

At $C\ge4$ two nonadjacent degree-two vertices can be removed with
their neighbours for cost at most six. The remaining cap is at most
$C-2$. A pentagon and two matching anchors add seven. Thus there are
**at most two** degree-two vertices in a graph surviving these repairs.
If there are two, they are adjacent. Each degree-two vertex is on a
pentagon. At $C\ge8$, there are also at most seven vertices of degree
at most three by [Credit §3](Credit.md).

[Critical.md](Critical.md) strengthens the adjacent case. In a path
$x,p,q,y$ with middle degrees two, the endpoints must have identical
neighbourhoods outside the path. Such a pair must lie on at least
three pentagons. The proof uses a four-cycle repair that works if
the remainder after deleting three vertices admits any second
neighbourhood at one of its vertices, at fixed cap. Ruling out
even the identical-neighbourhood form in **abstract connected
blocked critical graphs** at cap $C$ is equivalent to proving

$$
                        M_3(C)\ge M_3(C-1)+4 .
$$

The converse expands a vertex of an edge-minimal extremal graph at
the lower cap into the indicated path, preserving blockage and
criticality. At $C=3$ this gives an actual eight-vertex obstruction.
The equivalence supplies no capped noncolourable host realising it.

[Paired.md](Paired.md) goes back to the **two actual signs** to
obtain information absent from the single-graph problem.

* In a completed one-deletion first failure the two sets of degree-two
  vertices are disjoint. Even before completion a common degree-two
  vertex would need two bare old edges and no old marked neighbours.
* If the adjacent pair in one actual side has a marked middle edge,
  it lies on at least **five** pentagons of that side. The common
  external neighbourhood is also forced into the opposite sign
  at both middle vertices. This case requires $C\ge10$.

These paired conclusions depend on the original safety implication
for independent sets and need not hold after independently trimming
the two sides. The remaining question includes the unpaired sparse
vertices and, especially, the case of minimum degree at least three.

## 4. Reproduction and verification status

Run **python3 -B RamseyRelative/Folding/check.py** from repository
root. [Checks.txt](Checks.txt) records the six standard-library
controls, including dynamic replay, mixed costs, the four-cycle
construction and paired link exchanges.

| Control | Labelled orders | Eligible | Failures |
| --- | --- | ---: | ---: |
| Degree-two folds | 3–6 | 13,041 | 0 |
| Paths up to reversal, endpoint edge allowed | 4–6 | 6,144 | 0 |

Of the 6,144 paths, 3,072 already have the endpoint edge. Counting
oriented induced paths instead happens to give the same 6,144.
The fold control verifies the exact independence shift on all
15,621 degree-two centres, including 2,580 inadmissible ones.
It constructs and checks the full one-vertex gain in every eligible
case. None of the finite controls is a premise of a general proof.

[Fold.lean](Fold.lean) gives a standalone proof draft for the transfer
maps, independence shift, triangle criterion, preservation of blockage
and criticality, and the critical square exclusion. [Lean.md](Lean.md)
lists its scope. **No Lean compiler is available in this workspace.**
The source is uncompiled and separate from the verified endpoints.
