# Extending a winning pair

Take any finite triangle-free $H$ on $F$ of rank $\alpha(H)\le C$.
Let $B$ be any triangle-free extension at cap $C$ by $p,q$, with
rows $P,Q$ in $F$ and actual pair edge bit $e$. A top or near in a
specified graph means any independent set of size $C$ or $C-1$,
respectively. No containment in a larger set is required.

## 1. Forced erasures

Fix the whole third neighbourhood $A\subseteq V(B)$, including its
possible new neighbours. Put $D_A=E(B[A])$. With all incidences of $p,q$
frozen, erasures alone suffice at budget $b$ **if and only if**

* $D_A$ consists of at most $b$ pairs in $F$,
* $A$ hits every top of $B$,
* $\alpha(B-D_A)\le C$.

Each edge inside $A$ would force a triangle. All other erasures can be
restored, since the restored graph without the last vertex is still a
subgraph of $B$, the row stays independent and rank cannot increase.
A newly independent set must contain both ends of a forced erasure.
Thus a missed top avoiding $A$ cannot be new. Equivalently
$(B-D_A)-A=B-A$. Sets using the new vertex give exactly the second
test and all others the third.

For the last test use closed neighbourhoods in the **original** $B$,
writing $f(U)=\alpha(B-\bigcup_{x\in U}N_B[x])$.

| Erasures | Necessary and sufficient cap tests |
|---|---|
| $uv$ | $f(\{u,v\})\le C-2$ |
| $uv,uw$ | Both single tests and $f(\{u,v,w\})\le C-3$ |
| $uv,xy$ on four points | Both single tests and, if there is no cross edge between the pairs, $f(\{u,v,x,y\})\le C-4$ |

A set using just one erasure was available after that erasure alone.
Each single test is necessary by monotonicity. A set using both must
contain their entire endpoint union $U$. The two leaves in the shared
case are nonadjacent by triangle-freeness. For disjoint edges a cross
edge prevents simultaneous use (and would itself be a further forced
edge if all ends are in $A$). Otherwise all of $U$ is available and
its best completion has size exactly $f(U)$.

Both joint checks matter. At cap four take a three-vertex path and two
isolates, erasing both path edges. For disjoint erasures take the two
end edges of a five-vertex path plus one isolate. Each single erasure
leaves rank four, both leave five.

**Mixed changes.** Erase $uv$ and insert $xy$. Require no common
neighbour of $x,y$ in $B'=B-uv$. Every $(C+1)$-set of $B'$ is
$u,v$ plus an independent $(C-1)$-set in the exterior defining
$f(\{u,v\})$. Thus the insertion pays the old cap exactly when both
$x,y$ belong to every such completed set. Now check independence
of $A$ and $\alpha((B'+xy)-A)\le C-1$. If $u,v\in A$ one need only
hit the tops of $B$ surviving the insertion. For instance at cap four
take $B$ consisting of $uv$ and three isolated vertices $w,p,q$.
Erasing $uv$ for $A=\{u,v\}$ exposes the entire five-set. Inserting
$uw$ kills it and the third vertex works. The [main example](README.md)
excludes every mixture even with the pair completely free.

## 2. Varying the pair

For an exact search take a single final old graph $K$ at a time after
any allowed toggles. Reject triangles or rank above $C$. Enumerate
independent rows in $K$ hitting every top. Allow a pair edge only for
disjoint rows and a nonedge only when their union hits every near.
For a triple take any triangle-free edge choice satisfying all three
pair tests. If there are no new edges additionally require the whole
union to hit every independent $(C-2)$-set. Indeed the best completion
with independent new part $I$ is exactly
$$
 |I|+\alpha\left(K-\bigcup_{i\in I}R_i\right).
$$
This includes the empty part. It allows pairs that first work after
editing and tests every rank on that same graph.

The following restrictions apply on **each** side with a winning pair
in any failure of the two-edit question.

**Disjoint rows.** Choose $pq$ when $P,Q$ are disjoint. If $P\cup Q$
hits every near of $H$, it hits every top of the resulting $B$.
A top containing $p$ leaves a near missing $P$, and similarly for
$q$. Thus if there are at most two edges across $P,Q$ they must fail
a single or joint test in §1, or this very pair works with $A=P\cup Q$.
Alternatively if at most two cross pairs are missing and each has
no common neighbour in $H$, insert all missing cross pairs. This
preserves triangle-freeness since a triangle with two insertions
would need a same-shore edge. Every old top met both shores, so now
$\alpha(K)\le C-1$. Rebuild with $pq$, $p$ seeing just one old $v$,
and $r$ seeing $\{q\}\cup N_K(v)$, with no other incidences. This
is triangle-free. If $p,r$ both occur then $v$ can be adjoined to
the old part, and otherwise at most one new vertex occurs.

**A distance test with reselection.** In $X=B-p$ put $A=N_B(p)$,
which includes $q$ exactly when $e=1$. For any $v\in V(X)\setminus A$
let $D$ be all edges of $X$ from $A$ to $N_X[v]$, counting each once.
If at most two are old and $\alpha(X-D)\le C$, there is a gain of
three. In $X'=X-D$ install two nonadjacent vertices $p,r$ with rows
$$
       A\cup\{v\},\qquad A\cup N_{X'}(v).
$$
Both are independent by the cut and triangle-freeness. Each alone
costs one since $X'-A=X-A$ has rank at most $C-1$ by the original
pair. Missing both rows permits adjoining $v$ in $X-A$, costing two.
This covers even sets not extending to maxima. When $D$ is empty
this includes the distance filters of
[32 §1](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md).
For instance with $e=0$ and $v\notin P\cup Q$ at distance at least
three from $P$ in $H$, the cut is empty. For $e=1$ the extra condition
$N_H(v)\cap Q=\varnothing$ suffices. In a failure **every** cut of
the stated old cost exposes a $(C+1)$-set already without $p$.
The same holds with the pair reversed. Edges at $q$ are free to change.

**If every winning pair is nonadjacent.** Then all top-hitting
independent rows intersect each other. Suppose some $z$ lies in every
top and $\alpha(H)=C$. Put $T=H-z$, of rank $C-1$. If $z$ sees $v$,
every top minus $z$ is a maximum in $T$ avoiding $v$ and hence meets
$N_T(v)$. This gives disjoint rows $\{z\},N_T(v)$, impossible.
Thus $z$ is isolated and $T$ has no independent transversal of its
maxima, since any such transversal again pairs with $\{z\}$.
Conversely these conditions force every row to contain $z$.

In this case failure requires $T$ to be maximal triangle-free and
every edge critical for independence. Indeed take $u,v$ at distance
at least three in $T$, allowing different components. Use three
mutually nonadjacent vertices with rows
$$
 \{z,u,v\},\qquad \{z,u\}\cup N_T(v),\qquad \{z,v\}\cup N_T(u).
$$
Each pair covers $z$ and a closed neighbourhood, so a miss can
adjoin its centre in $T$. A triple miss can adjoin both centres.
This proves all ranks. Erasing any noncritical edge in $T$ also
supplies such centres, its ends. Thus one change suffices then.

**All pair completions.** If $x,y$ are at distance at least four
in $B$, insert $xy$ and use $N_B(x)\cup N_B(y)$ as third row. It
is independent. Every top of $B$ avoiding this row contains both
$x,y$ by maximality and is killed by the insertion. This also works
after any one cap-preserving erasure. Hence in a failure every
unedited winning completion is connected of diameter at most three,
every noncritical edge lies on a four-cycle and every edge of a
unique three-edge shortest path is critical. For the last two
claims erase the indicated edge. The former ends or the endpoints
of the latter path now have distance at least four.

## 3. Requested controls

**[36, Walk §§2–4](../36-synthesis/Walk.md), $d=3,g=2$.**
Keep both mutually nonadjacent free vertices with their original
two-contact rows. In each private layer take both ends of the first
switch edge. Their union is the third row, with no contacts at the
free vertices. Its only edges are the two switch edges.

With just one class represented, that class, targets and opposite
layer cost at most $m$ **including** selected free vertices. Each
costs its own unused free label, separate from target and auxiliary
charges. The represented layer with the core costs at most $k$.
An original top must use a full shore of its first switch by the
oversized shore bound and the nonswitch count, so hits the row.
With both classes or neither, $b>k+2$ here gives strict slack even
allowing both free vertices. After either or both erasures, using
both ends in a layer permits at most two points of that switch,
strictly below the layer bound by the same oversizing. Otherwise
the original layer bound persists. Thus both singles and the joint
cap test pass, including simultaneous use.

The other two spare rows in Walk §4 can also be kept. Give rows
$1,2,3$ these same first-switch ends, and at switch $j=2,3$ give
row $j$ the shore opposite $w_j$ and all others just $w_j$ in each
layer. Take no new edges. For a subset $I$ of the three the loss
per layer is at least
$$
 \mathbf1_{I\ne\varnothing}+\mathbf1_{|I|\ge2}|I\cap\{2,3\}|\ge |I|,
$$
or an empty or double-ended switch gives greater slack. Both free
rows keep their own charges. This recovers gain five.

**[32, original §4](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md).**
Again keep both free rows. Use representatives $0,1,4$ of one
chosen block in each system. The rung is present in just one of
the two blocks on the chosen side. This is the only forced erasure.
Any independent nine-set in either block, even after erasure, uses
three full nonconsecutive classes. Using both rung ends permits
at most eight points. Every full triple hits $0,1,4$ since the
other indices form two edges. With one represented class its
corresponding system must attain $k$ for a top, including the same
separate accounting for selected free rows. Hence the top hits
the row. With both or neither there is strict slack by
$b=105d>45d+2=k+2$. All block maxima stay at most nine and the
outer charges are intact, so the erasure passes the old cap test.
This control uses 32's different link hypotheses.

[controls.py](controls.py) checks local counts and examples.
The full-family checks above use the cited paper constructions.
