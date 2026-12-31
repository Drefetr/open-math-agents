# Two disjoint pairs without a Ramsey jump hypothesis

The width-two case of [ScalePayments](ScalePayments.md) has an unconditional answer on a cleared cut. It works for **every** exterior near-maximum. The proof uses the original order to obstruct a large family of simultaneous exchanges. It does not integrate Ramsey differences or use an independence preprint.

## 1. A finite bound

Let $G$ be four-clique-free, of safe rank $C$. Safety forbids all original bare edges and triangles. Let $S$ be safe of size $C$, and $O$ disjoint from $S$, with no bare edges across and no triangles using one point of $S$ and two of $O$. These are the [cleared cut](ExteriorContacts.md#1-one-clearing) conditions. In particular
$$
 i\in S,\quad t,x\in O\cap N(i),\quad t\ne x
            \quad\Longrightarrow\quad tx\notin E(G).             \tag{1}
$$
For $x\in O$ write $J_x=G[N(x)\cap S]$. It is triangle-free since $G[S]$ is. A safe subset of $O$ can join a subset of $S$ exactly when none of its links contains an edge on that subset.

Fix any originally safe $T\subseteq O$ and set $d=C-|T|$, $N=|O-T|$. Greedily take a new owner $t\in T$ and two disjoint edges of $J_t$ avoiding all previously reserved endpoints, until impossible. Write $m$ for the number of owners taken. With the right side interpreted as zero for $N=0$, **every such maximal allocation** satisfies
$$
 \boxed{\displaystyle d+5m\ \ge\
           \frac{N^2}{(C+1)N+2C^3}.}                              \tag{2}
$$
The bound holds with $O-T$ replaced by any candidate subset thereof and its size used for $N$.

### Free exchanges after removing the assigned endpoints

Let $P$ be the chosen owners and $Q$ their $4m$ endpoints. Put $T_0=T-P$ and $S_0=S-Q$. For each $t\in T_0$, $J_t[S_0]$ has matching number at most one. All its edges, if any, share a centre: three pairwise intersecting edges with no common point would form a triangle. Choose one centre for each nonempty link.

Let $B\subseteq S_0$ be the distinct chosen centres. The whole of $T_0$ can join $S_0-B$, so
$$
                   |B|\ge |T_0|-|Q|=C-d-5m.                     \tag{3}
$$
For each $i\in B$ keep one representative $t_i\in T_0$ centred there. They are distinct and $it_i$ is a real edge. In the family of pairs $\{i,t_i\}$ **every** choice of one point per pair is safe. Indeed the exterior portion lies in $T$, and choosing $t_i$ omits the centre of every remaining base edge it tips. We need no assumption that the common intersection of different maxima is large.

### Inserting outsiders simultaneously

On the candidates $O-T$ form a graph $F$. Keep original edges there. For each $i\in B$ add all edges between the candidate neighbours of $i$ and those of $t_i$. These two lists are disjoint by (1), so there is no self-conflict. For any independent $X$ in $F$, take $t_i$ whenever $X$ sees $i$ and take $i$ otherwise. No chosen representative sees $X$. Thus all $|B|+|X|$ points are safe.

In particular $\alpha(F)\le C-|B|$. Each neighbourhood in $G$ is safe, so $\Delta(G)\le C$. With $u_i,v_i$ the two list sizes and $e_0$ the original candidate edge count, the random ordering bound gives
$$
 C-|B|\ge \frac{N^2}{N+2e_0+2\sum_{i\in B}u_i v_i}
            \ge \frac{N^2}{(C+1)N+2C^3}.
$$
Indeed vertices earlier than all their neighbours are independent, and sum of reciprocal closed degrees is at least $N^2$ divided by their degree sum including loops. Combine with (3). This argument counts the actual crossed choices at one family of exchange pairs. Its auxiliary graph is not assumed four-clique-free.

## 2. At first-failure order

Suppose $n>M(C)$ at the least failing cap and $k=n-|O|=O(C^{1+g})$ for fixed $g<1$, as supplied after a stalled [exterior allocation](ExteriorContacts.md#1-one-clearing). By [classical Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $N=\Omega(C^2/\log C)$ for every $T$. Hence the right side of (2) is $\Omega(C/\log^2 C)$.

For **every** safe $T\subseteq O$ with $d=o(C/\log^2 C)$ we obtain
$$
                 m=\Omega(C/\log^2 C),\qquad d=o(m).
$$
Such a selection exists. Take an intrinsic maximum on $O$, which is originally safe. Its deficit is positive since any single point of $S$ could join it. Smaller-cap comparison gives $M(d)<k$ by disjoint union, so $d=O(C^{(1+g)/2}\sqrt{\log C})$. The same proof allows any further common deletion leaving total bill $o(C^2/\log^5 C)$, since $d^2=O((\text{total bill})\log C)$.

For every $A\subseteq P$ and $Z\subseteq S$ we now have
$$
             (S-Z)\cup A\text{ safe}\quad\Longrightarrow\quad
                              |Z|\ge 2|A|.                      \tag{4}
$$
Thus the total omission bill exceeds the actual deficit by an unbounded factor. More precisely, the *same* $T$ certifies every integer depth $d<D\le m$ at width two by restriction. Its owners are simultaneously safe. Independence of all owners is not required and does not follow.

### Second witnesses

The usual one-start-per-pair argument loses too much at width two. Instead allow **all four endpoints** of each owner's two pairs to participate. Greedily take a triangle on two still available endpoints and one unused point of $T-P$, reserving that point and the entire groups of both endpoints (one group when they coincide in owner). Stop when impossible. For $u$ choices at least $4(m-2u)$ endpoints from untouched groups remain. They can join the unused part of $T-P$ by maximality and the cut conditions. Hence
$$
          4(m-2u)+C-d-m-u\le C,\qquad 9u\ge3m-d .
$$
Charge each second triangle to either participating owner. Those owners are distinct, each still has two disjoint first pairs, and the second triangles have disjoint full reservations even when they use two groups. The charged subfamily alone still has omission price at least $2u\gg d$ in the sense that $d=o(u)$. Thinning to independent owners can reduce the total below this scale.

## 3. Scope of the advance

The [orientation control](ReverseStars.md#exact-cap-control-for-stars) has no owner with two disjoint link edges. Its entire exterior plays the role of $T$ and leaves no candidate outsiders. Inequality (2) identifies precisely where Ramsey order defeats that model, even if one permits some exceptional owners and endpoints.

At width three the leftover link can already contain two disjoint stars. One centre need no longer hit it, so choosing a representative may require other omissions. The free exchange proof does not give a growing width. Nor does (4) force the owners to enter an exact maximum or convert the comparison to an order gain. These are paper results. [Checks](free_exchanges.py) test the residual star extraction, all simultaneous representative choices, outsider insertion and second-witness accounting on finite cuts.
