# Let the Ramsey selection choose the exchange

[SharedDiamondPayments](SharedDiamondPayments.md) counts physical
vertices after fixing a switch. We can count **alternative ways of
returning the same vertex** before making the switch. A bare edge in
an auxiliary graph keeps two alternatives mutually exclusive. This
works even when there is no switch enabling all the advertised returns.

## 1. A simultaneous decoder

Let $G$ be $K_4$-free of safe cap $C$. The forbidden sets are its
triangles and its edges in no triangle. Let $P$ be independent,
$Y$ a disjoint deletion and $T$ an intrinsic maximum of
$H=G-(P\cup Y)$. Then $T$ is safe in $G$. Put $d=C-|T|$.
Allow a common omission $D\subseteq T$, write $T_0=T-D$ and
$b=d+|D|<C$. All subsequent safety tests use the **original** $G$.

Assign each participating $x\in P$ a point $a_x\in T_0$ such that
$T_0-a_x+x$ is safe. Write $A(X)=\{a_x:x\in X\}$. A token $i$
specifies a physical vertex $z_i\in V(H)-T$ and participating pivots
$X_i$ such that
$$
 (T_0-A(X_i))\cup X_i\cup\{z_i\}
$$
is safe. Empty lists are allowed. For a set $J$ of tokens put
$X(J)=\bigcup_{i\in J} X_i$ and use the same formula with $X(J)$
and all represented vertices to define $R(J)$.

Build a graph $F$ on tokens as follows.

* Require a compulsory edge between any two tokens for the same vertex.
* For each original forbidden clique $Q$ in the available universe,
  consider every inclusion-minimal list $J$ whose additions
  $X(J)\cup\{z_i:i\in J\}$ cover $Q-T_0$. Skip it if
  $A(X(J))$ meets $Q$. Otherwise make one pair in $J$ compulsory,
  except that for a triangle on three distinct exterior vertices
  one may instead insert the whole triangle as ordinary edges.

Each list has at most three members by minimality, and a surviving
list has at least two by individual safety. Additional compulsory
edges are allowed. Delete a transversal $B$ of triangles containing
a compulsory edge. Write $F'=F-B$.

**Theorem.** Every intrinsically safe $J$ of $F'$ gives a safe
$R(J)$ of size
$$
 |T_0|+|J|+|X(J)|-|A(X(J))|.                                  \tag{1}
$$
Indeed the compulsory edges left are bare. If a forbidden clique
survived, restrict to a minimal list covering its additions. Payments
only shrink under restriction, so that list was processed and
excludes $J$. The same-vertex edges give distinct returns. Finally
$F'$ is $K_4$-free since a four-clique could contain no compulsory
edge and would project to four distinct pairwise adjacent vertices
of $G$.

At a least failure, smaller-cap comparison gives
$$
                         |F'|\le M(b).                         \tag{2}
$$
Here $M(j)$ is maximum triangle-free order at independence number
at most $j$, including $M(0)=0$. More directly, if $F'$ is
triangle-free and $|F'|>M(h-1)$ then $d\ge h-|D|$ by (1).
This latter inference needs no inductive hypothesis. If it holds
for a maximum of $H$ and $0<h-|D|\le C$, then
$|P|+|Y|\le M(h-|D|)$ pays for the opening at a least failure
by comparison on $H$ and disjoint union. Only $P,Y$ are deleted.

## 2. Pricing actual surplus

For each payment point put a forest on the pivots paying that
point. For a forest edge $e$ let $L_e$ be tokens requesting both
ends. On any triangle-free induced subgraph $K$ of $F'$ take
$q_i$ to be simultaneous inclusion lower bounds in one distribution
of independent sets of $K$. Then
$$
 b\ \ge\ \sum_{i\in K}q_i+
       \sum_e\max_{i\in K\cap L_e} q_i,                         \tag{3}
$$
with empty maximum zero. For every outcome, the induced forest
on activated pivots has at most $|X(J)|-|A(X(J))|$ edges. Each
edge is activated with probability at least the displayed maximum.
This charges a shared saving once even if many requests use it.
Equivalently assign each edge to one maximizing token and weight
each token by one plus the number assigned to it. The same proof
works for **any** such assignment and a weighted independence bound.

There is a further saving when several tokens requesting the
same forest edge are pairwise adjacent in $K$. Their inclusion
events are disjoint. Thus the maximum in (3) can be replaced by
the maximum sum of $q_i$ over a clique in $K[L_e\cap V(K)]$.
In particular the two alternatives of one vertex may both
contribute to this sum.

One can use $q_i=1/(1+\deg_K i)$ by random local minima, or
$q_i=\kappa\log(2+\deg_K i)/(1+\deg_K i)$ for an absolute
$\kappa>0$ by mixing those minima equally with the distribution
of Martinsson and Steiner, [Local Shearer Bound, Theorem 1.2](https://arxiv.org/pdf/2501.00567).
The latter estimate is the only external input to (3). For example,
if one token activates $s$ pivots paying one point, a tree there
credits all $s-1$ additional returns.

## 3. A sharp control with fewer physical vertices than the opening

Let $F$ be any triangle-free graph of order $m$, independence
number $h$, and an induced matching $u_i v_i$ of size $r$.
Write $S$ for the unmatched vertices. Suppose $S\ne\varnothing$ and $F[S]$ has a proper
colouring with $c$ nonempty classes and $2r+c\le m$.
We realize $F$ exactly as the token graph, with
$$
 |P|=m,\qquad |V(H)-T|=m-r,\qquad C-|T|=h.
$$

Use one physical vertex per $w\in S$, retaining $F[S]$, and
one $z_i$ per matched pair. For each $i$ put in two bare switches
$p_i t_i$ and $p'_i t'_i$, with both $p$'s in $P$ and both
$t$'s in $T$. Add the triangle $z_i t_i p'_i$. Join the neighbours
of $u_i$ in $S$ to $p_i$ and those of $v_i$ in $S$ to $t'_i$.

Give each physical vertex $w$ (including the $z_i$) a private
$f_w\in T$ and the edge $wf_w$. For each colour class use one
gate in $P$ adjacent to its members and their private points.
Include all $z_i$ in one existing class, as they have no physical
neighbours among the returns.
Pad $P$ to size $m$ with unused gates. Give every gate two
private leaves in $T$. These are all vertices and edges.

The only triangles are the specified switch triangles and the
gate triangles $g w f_w$, by independence of the colour classes
and of each neighbourhood in $F$. Hence $G$ is $K_4$-free,
$P$ independent, and $H$ triangle-free. In $H$ each $wf_w$
is bare, so the independent $T$ is maximum. In $G$ a maximum
omits every gate in favour of its leaves.

Pay each participating $p$ with its matching $t$. The token for
$u_i$ returns $z_i$ requesting $p_i$, and that for $v_i$ returns
$z_i$ requesting nothing. Each $w\in S$ returns itself requesting
all $p'_i$ for which $w$ sees $v_i$ in $F$. For independent
tokens these switches work simultaneously. A selected $u_i$
removes $t_i$, a selected $v_i$ keeps $p'_i$ out, and the bare
contacts to $S$ are respected. The compulsory pairs are exactly
$F$: private alternatives, bare contacts within $S$, conflicts
at $p_i$ with $u_i$'s neighbours, and the triangle at $t_i,p'_i$
with $v_i$'s neighbours when the empty alternative is used.
This proves the lower bound $|T|+h$.

Conversely take a maximum in $G$. Keep its chosen vertices of
$S$. For each chosen $z_i$ choose token $u_i$ if $t_i$ is absent,
otherwise $v_i$ (then $p'_i$ is absent). Any conflict with $S$
forces **both** points of the corresponding switch absent.
Discard the offending matched token once regardless of its number
of conflicts. Distinct discarded tokens cost distinct empty switches.
What remains is independent in $F$, so the maximum has size at
most $|T|+h$. This verifies the cap even for returns outside
the proposed decoder.

In particular take $F$ of order $m=M(h)$ and rank $h$. Its maximum
degree is at most $h$. Greedily taking edges and removing both
closed neighbourhoods leaves at most $h$ isolated vertices at
termination, so one may use $r=\lfloor(m-h-1)/(2h)\rfloor$
edges for large $h$ and $c\le h+1$. This $r$ is unbounded.
For completeness $M(h)/h$ grows without bound already by sampling
$N$ vertices with edge probability $N^{-2/3}$: expected triangles
are at most $N/6$, and the expected count of independent sets of
size $\lceil 2N^{2/3}\log N\rceil$ tends to zero by the binomial
bound. Removing one vertex per triangle from a realization with
at most $N/2$ triangles and no such independent set suffices
(take $N=\lfloor h^{4/3}\rfloor$).

Thus the token count reaches the full opening bill $M(h)$ while
even the entire physical candidate set falls short by $r$.
For this choice the physical count might still exceed $M(h-1)$.
There is also a **strict separation at the inverse threshold**.
Instead take an extremizer of rank $h-1$ and append one isolated
vertex to make $F$. Now $m=M(h-1)+1$, and the same induced matching
argument still gives unbounded $r$. The tokens force a drop of $h$,
which pays $m$. Counting even all $m-r$ physical vertices against
Ramsey order gives at most $h-1$, which cannot pay $m$. This remains
true for the fixed opening and base under any pivot switches:
each participating switch is neutral, and gates cannot pay for
themselves from their two leaves. A different argument using the
structure of a physical return graph could still succeed. The
controls have leaves and are not extremal failures.

## 4. Remaining obstruction

At most two tokens per vertex can survive, and two surviving
alternatives must have disjoint open neighbourhoods in $F'$,
since their compulsory edge is bare. Thus a common opponent
destroys the extra count even when both alternatives are sound
individually. The construction realizes unboundedly many pairs
without such an opponent. Existence of enough alternatives or
forest savings in an actual least failure remains open.

[Finite checks](alternative_tips.py) recompute original and
intrinsic cliques separately and check the decoder and the cap.
