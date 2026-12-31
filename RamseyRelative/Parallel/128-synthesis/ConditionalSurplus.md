# Keeping a Ramsey surplus while extending a safe pool

A large supply of exterior diamonds raises a selection question. Can the pivots be changed so that a cheap additional return is impossible **at every depth**, while still forcing many diamonds? The answer is yes whenever the original pool has a positive surplus of individually available vertices over its smaller Ramsey order. The surplus pays a linear penalty for further extensions. The terminal graph has expansion on conditional safe sets, measured by the actual Ramsey differences plus that penalty.

In the large-neighbourhood regime of [ReservedBoards](ReservedBoards.md) this forces another phenomenon. On a large set away from the centre one finds either many original bare edges or many edges supported by **new pivots outside the original neighbourhood**. The original low-multiplicity contacts alone cannot supply the expansion.

## 1. The available vertices

Let $G$ be four-clique-free, safe rank at most $C$, with original bare edges and triangles forbidden. Use one graph of order $n=M(C)+e$, $e>0$, at the least failing cap. It may have maximum order. We use smaller-cap comparison for all induced graphs with their witnesses recomputed. Put $M(0)=0$ and $\Delta_j(r)=M(r)-M(r-j)$.

For a nonempty originally safe $P$ write
$$
 r=C-|P|,\qquad W(P)=\{v\notin P:P+v\text{ is originally safe}\},
 \qquad s(P)=|W(P)|-M(r).
$$
On $W=W(P)$ form $F_P$ of original bare edges and edges with a tip in $P$. A set $I\subseteq W$ can be added to $P$ precisely if it is independent in $F_P$ and triangle-free in $G$. Call it admissible. This follows by considering each forbidden clique according to its number of vertices in $I$.

Let $T(I)$ be the vertices of $W-I$ that are tips of edges inside $I$. Write $N_F[I]$ for the union of $I$ and its neighbours in $F$. Exactly
$$
 W(P+I)=W-\big(N_{F_P}[I]\cup T(I)\big).                           \tag{1}
$$
In particular for $G$-independent $I$ there is no tip term.

A separate hypergraph $\mathcal D_P$ on $W$ consists of the triangles of $G[W]$ having an edge with a tip in $P$. Count a triangle just once. For any transversal $Z$ of these triples every intrinsic safe selection of $G[W-Z]$ can take back $P$ in $G$. A selected edge tipped by $P$ would need a surviving tip in $W-Z$, giving a missed triple. Single-vertex obstructions are absent by availability. Consequently
$$
                    \tau(\mathcal D_P)\ge s(P).                    \tag{2}
$$
A cheaper transversal actually constructs a smaller-cap counterexample. This is the [record deletion](ReservedBoards.md#1-a-deletion-or-a-common-assignment) after removing all singleton records. The graph $F_P$ uses every pinned edge, even one with no tip left in $W$. Only the latter tip makes it relevant to (2).

## 2. A common extremal pool

Start with a nonempty safe $P_0$, $r_0=C-|P_0|$, $s_0=s(P_0)>0$. Necessarily $r_0>0$, since a full set has no available vertex. Choose any $0<\lambda<s_0/r_0$. Maximize
$$
                  s(P)-\lambda(C-|P|)
$$
over safe supersets of $P_0$, breaking ties by larger cardinality. One can instead maximize over all nonempty safe pools if retaining the seed is unimportant.

**Theorem.** At the same maximizing $P$, with $r=C-|P|$, $W=W(P)$ and $F=F_P$,
$$
 \begin{aligned}
 s(P)&\ge s_0-\lambda(r_0-r)>0,\\
 |N_F[I]\cup T(I)|&>\Delta_j(r)+\lambda j
               &&(I\text{ admissible},\ j=|I|>0),\\
 \delta(F)&>\Delta_1(r)+\lambda-1,\\
 \nu(\mathcal D_P)&\ge\left\lceil (s_0-\lambda(r_0-r))/3\right\rceil .
 \end{aligned}                                                       \tag{3}
$$
Here $\nu$ counts vertex-disjoint exterior triples. Their pivot tips may repeat. In particular $r>0$.

**Proof.** Comparing with the seed gives the first line. The score change on adjoining $I$ is $\Delta_j(r)+\lambda j-|N_F[I]\cup T(I)|$ by (1). It must be strictly negative even at a tie in the score. Singletons give the degree bound. The union of any maximal triple matching hits all triples, so (2) gives the last line. This part needs only a sequence of extensions until no nonempty admissible extension has nonnegative score change.

The full maximization also handles exchanges. Release $A\subseteq P-P_0$ and put $Q=P-A$, $a=|A|$, $g_A=|W(Q)|-|W|$. With $I$ admissible at $Q$ of size $j$, measure $T_Q(I)$ and the closed neighbourhood in $W(Q)$. Then
$$
 |N_{F_Q}[I]\cup T_Q(I)|\ \ge\
 g_A+M(r)-M(r+a-j)+\lambda(j-a),                                  \tag{4}
$$
strictly for $j>a$. This follows by comparing $Q+I$ directly with $P$. For $I=\varnothing$ it bounds $g_A$ by $M(r+a)-M(r)+\lambda a$. At $j=a$ the new losses must cover all released availability. In the unrestricted version any release leaving $Q$ nonempty is allowed. No separate optimizers or monotonicity of jumps are involved.

## 3. How much expansion can the original pivots supply?

Use the seed-preserving version. Let $E_0$ be an upper bound on the number of edges in $G[W(P_0)]$ with at least one tip in $P_0$. Let $b$ count original bare edges in $W$, and let $E_+$ count edges of $G[W]$ with a tip in $P-P_0$ and none in $P_0$. Set $l=\Delta_1(r)+\lambda-1$ and $w=|W|$. Then
$$
                b+E_+ > lw/2-E_0 .                                \tag{5}
$$
Indeed $W\subseteq W(P_0)$ and the three types account for all edges of $F$. In particular, writing $d_i(v)=|N_G(i)\cap N_G(v)\cap W|$, we have
$$
              \sum_{i\in P-P_0}\sum_{v\in W\cap N_G(i)}d_i(v)
                       > lw-2E_0-2b.                               \tag{6}
$$
The left side counts twice each edge of each new pivot link. An edge shared by several new pivots only helps this inequality.

There is a local version covering *every* admissible $I$ in $W$. Let $B_I$ consist of its exterior original bare neighbours in $W$, and $D_I$ of its exterior neighbours along edges tipped by $P_0$. Then more than
$$
                \Delta_j(r)+(\lambda-1)j-|B_I\cup D_I\cup T(I)|
$$
distinct vertices outside $I$ must be reached along edges newly pinned by $P-P_0$. This uses (3) before summing degrees.

## 4. Consequence at the diamond scale

Take $P_0=N_G(x)$ of size $p\ge\eta C$ with $\eta>0$ fixed. The neighbourhood is safe because every internal edge has tip $x$ and a triangle would give a four-clique. Suppose the number of exterior points blocked individually is $o(C^2/\log C)$. These are exactly the points with a bare neighbour in $P_0$ or tipping an internal edge of $P_0$. The [large-neighbourhood hypotheses](ReservedBoards.md#4-actual-diamonds-around-a-centre) suffice. Suppose also every edge from $P_0$ to available points other than $x$ has at most $D_0=o(C/\log^2 C)$ tips in $G$. If $x$ is available it is isolated in $G[W(P_0)]$.

Disjoint union and the [Ramsey growth estimate used earlier](RankLoss.md#1-the-price-through-a-vertex) give
$$
 s_0\ge e+M(p)-p-o(C^2/\log C)=\Omega_\eta(C^2/\log C).
$$
Choose $\lambda=s_0/(2r_0)$. Then $\lambda=\Omega_\eta(C/\log C)$, $w\ge s(P)\ge s_0/2$, and at least $s_0/6$ exterior triples are disjoint at the new pool. As in ReservedBoards, $E_0\le p C D_0/2=o(C^3/\log^2 C)$ by summing degrees in the old pivot links.

It follows from (5) that at least one of the two following graphs **in the same $W$** has $\Omega_\eta(C^3/\log^2 C)$ edges and a nonempty subgraph of minimum degree $\Omega_\eta(C/\log C)$.

* The original bare graph.
* The edges newly pinned by $P-P_0$.

Indeed one of the two graphs has more than $lw/8$ edges for large $C$. Prune vertices of degree below $l/8$. In the second case some $\Omega_\eta(C/\log^2 C)$ distinct new pivots each have $\Omega_\eta(C^2/\log^2 C)$ edges in their link restricted to $W$. To see this, the sum over at most $C$ pivots is at least $E_+$ and each contributes at most $C^2/2$ by neighbourhood safety. Discarding contributions below half the guaranteed total divided by $C$ retains at least half that total. In particular each of those pivots has some contact into $W$ with $\Omega_\eta(C/\log^2 C)$ tips in $W$. These pivots are outside $N[x]$ for large $C$ since $x$ has no contacts into $W$.

Thus a sparse seed with few individual blockers cannot remain surrounded entirely by low bare degrees and uniformly low link multiplicities. The second outcome concerns actual triangle supports, not a residual graph. A newly pinned edge need not have a further tip in $W$. The packing in (3) does not assert that its triples use these new pins.

## 5. Releasing pivots on the same exterior

Fix $W$ from (3), without enlarging it on release. For $A\subseteq P$ with $a=|A|<|P|$ and any $Z\subseteq W$,
$$
 \tau\big(\mathcal D_{P-A}[W-Z]\big)
           \ge s(P)-\big(M(r+a)-M(r)\big)-|Z|.                     \tag{7}
$$
Indeed every point of $W$ remains individually available. Delete a transversal inside $W-Z$ and return $P-A$ exactly as in (2). This uses smaller-cap comparison at $r+a$. Here even seed pivots may be released. The return uses only the fixed $W$ and does not count other points available after release.

For integers $1\le b\le |P|$ and $k\ge1$, if
$$
            3(kb-1)+M(r+b-1)-M(r)<s(P),                            \tag{8}
$$
one can pack $k$ batches of $b$ diamonds with distinct pivots per batch and all exterior vertices disjoint throughout. Within a batch veto the pivots already used there as $A$, and let $Z$ contain all earlier exterior triples from every batch. Equation (7) leaves a triangle with an edge tipped by an unspent pivot. The two tips are nonadjacent by four-clique exclusion. Restart only the pivot list for the next batch. If the required triangle is absent, $G[W-Z]$ is the explicit smaller-cap contradiction.

In Section 4 take
$$
 b=\min\{|P|,\lfloor s(P)/(4(C+1))\rfloor\},\qquad
 k=\lfloor s(P)/(6b)\rfloor
$$
for sufficiently large $C$. The elementary jump bound $M(j)-M(j-1)\le j+1$ follows by removing a closed neighbourhood from a triangle-free extremizer. Then (8) holds, $b=\Omega_\eta(C/\log C)$ and $kb=\Omega_\eta(C^2/\log C)$. Unlike [ReservedBoards](ReservedBoards.md), these batches need no tip multiplicity bound at the terminal pool. They do not promise simultaneous membership of the endpoints in a short list of selections.

## 6. Scope

The first two lines of (3) are selection statements. The smaller-cap theorem enters through (2), and a violation of that price gives an explicit reduction. Neither dense alternative in Section 4 is ruled out here. The result does not say that a seed satisfying the asymptotic hypotheses exists. [Checks](conditional_surplus.py) compare the availability and exchange formulae with direct safe sets and test the distinction between pinned edges and supported triples.
