# Rotating a dense link to obtain supported mandatory edges

A mandatory edge counted by [ConditionalSurplus](ConditionalSurplus.md) can have **no remaining tip at all** in the available exterior. The remedy here is to change the pool. A pivot $i$ and two exterior points $v,w$ form a triangle. Use $v$ as the new pivot. The edge now required is $iw$, and other neighbours of $w$ in the old link at $i$ provide its remaining tips. A single sample can make many such changes together.

In the large-neighbourhood regime, either the original bare graph is dense on the available set, or one new safe pool of positive Ramsey surplus has $\Omega(C^2/\log^3 C)$ distinct mandatory edges, **each with $\Omega(C/\log^2 C)$ available tips**. This works even if every old pin used in the construction was bare inside the old exterior.

## 1. Exact compatibility of a change

Use a four-clique-free graph $G$ of safe rank at most $C$. Every degree is at most $C$ because a neighbourhood contains no triangle and every internal edge has a tip. Safety and availability below use the original bare edges and triangles. For a nonempty safe seed $P_0$ put
$$
 W_0=\{u\notin P_0:P_0+u\text{ safe}\},\quad
 r_0=C-|P_0|,\quad s_0=|W_0|-M(r_0)>0.
$$
Take a safe $P\supseteq P_0$, put $A=P-P_0$ and $W=W(P)$. A pin on an exterior edge means it has a tip in the pool. Call a pin supported if the edge also has a tip in the available exterior.

Take $i\in A$, $v,w\in W$ with $ivw$ a triangle and $vw$ not pinned by $P_0$. Let $t\in W-\{v\}$ complete a triangle on $iw$. Then $vt$ is absent by four-clique exclusion. All three of $i,w,t$ are available at $P_0+v$.

Indeed $P_0+i+v$ is safe by availability at $P$. The pair $vw$ is marked and has no seed tip. The point $t$ has no contact with $v$. Thus $iw$ is pinned by $v$ with surviving tip $t$. This argument does not require a second tip on $vw$.

For a single $v$, many choices of $w,t$ may work. For simultaneous changes we will use an independent $I\subseteq W$ and the common pool
$$
                            Q=P_0\cup I .
$$
For each choice at $v\in I$, it suffices that $I-v$ avoid the closed neighbourhoods of $i,w,t$. Every set $I$ independent in $G$ is admissible at the seed. Moreover
$$
                    s(Q)\ge s_0-(C+1)|I|+\Delta_{|I|}(r_0),         \tag{1}
$$
by deleting the closed neighbourhood of $I$ from $W_0$. This estimate uses the seed directly. The intermediate pool $P$ supplies contacts and need not be retained.

## 2. Simultaneous selection lemma

Suppose $L\subseteq W$ has $l\ge2$ vertices. For each $v\in L$ fix one $i_v\in A$, a list of $d\ge2$ distinct choices $w$ as above, and for each $w$ a list of $d$ distinct tips $t$ as above. All lists are chosen in the actual graph and may overlap freely.

Choose an integer $m\ge1$ satisfying
$$
              32(C+1)(m-1)\le l-1,\qquad 2(C+1)m\le s_0.           \tag{2}
$$
Then one can take $m/2\le |I|\le m$ with $s(Q)\ge s_0/2$. For each $v\in I$ there are at least $d/2$ distinct edges $i_vw$ pinned by $v$, each with at least $d/2$ tips in $W(Q)$. The centres $i_v$ are distinct, the lists of leaves $w$ are disjoint across centres, and no leaf is a centre.

**Proof.** Sample a uniform $m$-subset $J$ of $L$. At a sampled $v$, count an ordered choice $(w,t)$ as surviving if $J-v$ avoids the four closed neighbourhoods of $v,i_v,w,t$. Conditionally on sampling $v$, its failure probability is at most $4(C+1)(m-1)/(l-1)\le1/8$ by a union bound. The expected total number of surviving choices is at least $7md^2/8$. Fix an outcome attaining this. Keep as $I$ the sampled points with at least $3d^2/4$ surviving choices each. At least half the sample remains. At each retained point at least half the leaves have at least $d/2$ surviving tips, by counting the choices. The retained pivots are independent. Every retained centre and leaf sees exactly its own pivot among $I$, proving disjointness since centres are in $A$ and leaves in $W$. Section 1 proves availability and (1) pays the cost. Tips may coincide between different edges. Within each centre one can choose distinct tips for $\lceil d/2\rceil$ of the edges greedily. None can be a leaf there since tips miss $v$.

**Independent choices on a common exterior.** For every $J\subseteq I$ use $Q_J=P_0\cup J$. The entire set $W(Q)$ remains available at $Q_J$, and (1) still gives surplus at least $s_0/2$. Each displayed edge $i_vw$ is mandatory at $Q_J$ **exactly when** $v\in J$. It is originally marked, has no seed tip because $w\in W(P)$ and $i_v\in P$, and sees no other common tip in $I$. All the displayed supports stay in the common exterior. In particular the pair $\{i_v,w\}$ itself is intrinsically safe there and can accompany precisely the choices omitting $v$. Different subsets therefore yield $2^{|I|}$ distinct patterns with actual pair witnesses. This does not assert joint safety of pairs from different centres.

## 3. Finding the lists from the surplus price

Use the terminal pool $P$ from [the extension theorem](ConditionalSurplus.md#2-a-common-extremal-pool) with $\lambda=s_0/(2r_0)$. Put $r=C-|P|$, $n_W=|W|$, $a=|A|$, $D=\Delta_1(r)+\lambda-1$. Every vertex in $W$ has more than $D$ neighbours along original bare edges or pins from $P$. Let $b$ count original bare edges within $W$ and let $E_0$ bound the pins from $P_0$ there.

Suppose integers $k\ge1$ and $d\ge2$ satisfy
$$
  2(b+E_0)\le Dn_W/16,\quad
  aC\le k n_W/8,\quad
  (d+1)aC\le Dn_W/16,\quad kd\le D/4.                              \tag{4}
$$
Then the list hypothesis of Section 2 holds with a domain of size at least $3n_W/8$, whenever that size is at least two.

First discard the at most $n_W/4$ vertices with more than $D/4$ old contacts (bare or seed-pinned), and the at most $n_W/8$ vertices with more than $k$ neighbours in $A$. Here and below discarding only restricts the choice of $v$. For each $i\in A$ form the link $G[N(i)\cap W]$. Count ordered incidences $(v,i,w)$ in which $vw$ is an edge of this link and $w$ has link degree less than $d+1$. There are at most $(d+1)aC$ of them. Discard the at most $n_W/4$ vertices $v$ with more than $D/4$ such incidences.

Each remaining $v$ has more than $D/2$ distinct newly pinned neighbours $w$ with a qualifying owner $i$. A lost neighbour accounts for at least one discarded incidence. There are at most $k$ possible owners at $v$, hence some owner supplies $d$ distinct leaves. Each leaf has at least $d$ other link neighbours to serve as tips, as required.

## 4. Consequence for large neighbourhoods

Use precisely the [large-neighbourhood seed hypotheses](ConditionalSurplus.md#4-consequence-at-the-diamond-scale). In particular $P_0=N(x)$ has size at least $\eta C$ for fixed $\eta>0$, the number of individually blocked outsiders is $o(C^2/\log C)$, and every edge from $P_0$ to $W_0-\{x\}$ has $o(C/\log^2 C)$ tips uniformly. The earlier estimates give
$$
 s_0,n_W=\Omega_\eta(C^2/\log C),\quad
 D=\Omega_\eta(C/\log C),\quad E_0=o(C^3/\log^2 C).
$$
If the first inequality of (4) fails, $b=\Omega_\eta(C^3/\log^2 C)$ and the bare graph on $W$ has a nonempty subgraph of minimum degree $\Omega_\eta(C/\log C)$ by pruning. Otherwise $a\le C$ allows $k=\lceil K\log C\rceil$ for a sufficiently large constant and $d=\lfloor cC/\log^2 C\rfloor$ for a sufficiently small positive constant. Take $m=\lfloor c'C/\log C\rfloor$ for a sufficiently small positive $c'$. All the inequalities hold for large $C$.

In the latter case $Q$ retains surplus $\Omega_\eta(C^2/\log C)$. There are $\Omega_\eta(C/\log C)$ distinct centres and distinct new pivots in correspondence. Each centre has $\Omega_\eta(C/\log^2 C)$ leaves and every such edge has $\Omega_\eta(C/\log^2 C)$ available supports, proving the assertion at the start. These incidences give $\Omega_\eta(C^3/\log^5 C)$ distinct diamonds, counting the pinned edge and the pair of tips. These diamonds can share vertices.

## 5. What this does and does not pay

All the displayed new pins can be disabled just by deleting their centres. Nevertheless after deleting **all** these centres, the remaining exterior still needs a large transversal of the triangles pinned by the seed. To see the seed-only conclusion use $W(Q)\subseteq W_0$ and apply smaller-cap comparison at $r_0$ on $W(Q)$ minus the centres. Its surplus over $M(r_0)$ is at least $s_0-(C+2)m$ by (1) before the Ramsey credit. Thus any cheaper transversal of the seed-pinned triangles there gives a smaller-cap contradiction. The new edges therefore coexist with a distinct requirement off the centres. A transversal restricted to the centres leaves that requirement untouched.

[Checks](rotated_pins.py) verify the local change, survival rule and list counting. Whether the two requirements can always be converted into an affordable deletion remains open.
