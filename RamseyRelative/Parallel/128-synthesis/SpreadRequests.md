# Spreading one exact maximum by separated requests

The concentration alternative of [PartialRows](PartialRows.md) is impossible throughout its stated exponent range. The key bound is on **all** neighbours in the low-price set, even when their edges have no active role. One can choose many requests with mutually anticomplete rows there. A single maximum realizes the resulting spread.

If the common comparison still fails, the split triangles can be required at owners on disjoint triangles of the opposite type in that very maximum. The requested labels may come from any prescribed positive-density region. No tie-break on marks is needed.

## 1. A finite packing inequality

Use a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at the least failing cap. Safe sets avoid original bare edges and triangles. Every neighbourhood is safe, so the maximum degree is at most $C$. Let $Q_v$ be a minimum cover of the singletons and pairs blocking $v$ (bare neighbours and pairs completing a triangle at $v$). Set $q_v=|Q_v|$, and for $h\ge 1$ let
$$
 Z=\{v:q_v<h\},\qquad H=V-Z,\qquad
 d_h=\max\{0\le d\le C:M(d)\le (h+1)d\}.
$$
Here $M(d)$ is maximum triangle-free order at independence number at most $d$.

As in [PartialRows, Section 2](PartialRows.md#2-consequence-of-concentration), $|Z|\le(h+1)d_h$ by successive returns and smaller-cap comparison. More importantly,
$$
               \alpha(G[Z])\le d_h,\qquad
               |N(v)\cap Z|\le h+d_h\quad(v\in Z).                 \tag{1}
$$
Indeed an independent set of $d$ low-price points returns simultaneously after removing those points and their covers, at cost at most $(h+1)d$. For $d>0$ the bill must exceed $M(d)$ by smaller-cap comparison and disjoint union. For the second bound, the neighbours of $v$ outside $Q_v$ are independent since every edge there would evade its cover. Apply the first bound within $Z$.

For any $P\subseteq H$, join two of its labels if they are adjacent in $G$, or if there is an edge between their open neighbourhoods in $Z$. For $z\in Z$ write $l_z=|N(z)\cap P|$. The resulting graph on $P$ has at most
$$
           e(G[P])+\sum_{uv\in E(G[Z])} l_u l_v
           \ \le\ C|P|/2+|Z|(h+d_h)C^2/2                       \tag{2}
$$
edges. For any nonempty $P$ some original maximum $S$ satisfies
$$
 \boxed{\displaystyle |S\cap H|\ge
       \frac{|P|^2}{(C+1)|P|+|Z|(h+d_h)C^2}.}                    \tag{3}
$$
In fact take any independent set $A$ in the graph just constructed. A random ordering, retaining vertices earlier than all their neighbours, gives size at least the displayed bound by Cauchy-Schwarz. Put $R=N(A)\cap Z$. It is safe since each constituent row is safe and distinct rows are anticomplete. A bare neighbour in $Z$ of any label is isolated in $G[R]$, even if rows overlap.

Add one vertex seeing just $R$. No four-clique forms and no old bare edge gains a tip. By maximum order an original maximum $S$ can accompany the new vertex. Thus $S$ avoids the isolates of the row and takes no edge in it. Consequently
$$
                         (S\cap Z)\cup A\text{ is safe}.          \tag{4}
$$
No bare contact or triangle through one label survives and $A$ is independent. This proves (3). In fact for any $A'\subseteq A$, delete from $S$ just the high-price points in $N[A']$. Then insert $A'$. Any surviving conflict through a label would violate (4) or use a deleted neighbour. Therefore $|S\cap H\cap N[A']|\ge |A'|$. Hall matches every request to a distinct high-price point in this very $S$, along equality or an original edge.

## 2. Unconditional spread

By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $d_h=O(h\log(2+h))$. For
$$
 h=C^{1/2+\epsilon},\qquad 0<\epsilon<1/6
$$
we have $|Z|=O(C^{1+2\epsilon}\log C)=o(n)$. Intersect any prescribed region of size $\Omega(n)$ with $H$ to form $P$. Since $n=\Omega(C^2/\log C)$, (3) gives
$$
           |S\cap H|=\Omega(C^{1/2-3\epsilon}/\log^4 C)
$$
as a lower bound, with equally many distinct requests matched from the region. This contradicts the concentration hypothesis $m\le C^a$ of PartialRows whenever $a+3\epsilon<1/2$. In particular no distinction between active and inactive row edges is needed. The maximum is exact at $C$, with no rank loss from passing to a subgraph.

## 3. Coupling the requests to the surviving obstruction

Take $f=\lfloor C^\alpha\rfloor$, $t=\lfloor C^\beta\rfloor$, $g=2\alpha+\beta$, with $\alpha,\beta>0$. Choose $\epsilon,a$ satisfying
$$
         g<2\epsilon,\qquad 2g<a,\qquad a+3\epsilon<1/2.
$$
These choices exist for $g<1/7$. The desired comparison on $S$ is [the one in PartialRows, Section 3](PartialRows.md#3-when-a-maximum-spreads-out): $f$ independent owners with $t$ disjoint full records each, all first blockers in one safe $T$ outside $S$, with $C-|T|=O(\sqrt{Cft\log C})$. We prove the following alternative **for each prescribed positive-density region**.

Either the comparison succeeds on an exact maximum, or there exist one exact maximum $S$, one $b\notin S$, and $\Omega(C^{a-g})$ distinct $i\in S\cap H$ with both properties below.

1. There are disjoint original triangles $i j_i p_i$ with $j_i\in S$, and $p_i$ outside $S$ in the prescribed region. The $p_i$ are independent, with mutually anticomplete neighbourhoods in $Z$. They are nonadjacent to $b$.
2. Each such $i$ has $\Omega(C^{1/2+\epsilon-g})$ original triangles $ixy$ with $x,y\notin S$, $x\in N(b)$ and $y\notin N[b]$, with disjoint pairs at that owner. We can retain $\Omega(C^{1/2+\epsilon-a})$ pairs per owner **globally disjoint**, also avoiding all $p_i$.

### Preparing the requests before the maximum is known

Put $F=f^2$, $L=100Ft$, $k=\lceil 2C^a\rceil$. For every possible $B\subseteq V$ with $|B|\le4Ft$ put $W_B=V-N[B]$. For $v\in W_B$ let $q_v^B$ measure only original blockers wholly in $W_B$. Define
$$
 u=C^{(1+g)/2}\log C,\qquad
 D_B=N[B]\cup\{v\in W_B:q_v^B\le u\}.
$$
Successive returns after deleting $N[B]$ show $|D_B|=O(C^{1+g}\log^3 C)$. Indeed peel cheap vertices with their restricted covers, always charging at most $1+u$ per step. If there are $d>0$ steps then $M(d)<|N[B]|+(1+u)d$. Since $d\le C$ and $M(d)=\Omega(d^2/\log C)$, this gives $d=O(u\log C)$, as required. All these prices use original witnesses.

Enlarge $D_B$ to $D_B^+$ by adding every bare neighbour of each member having **global bare degree** at most $2L+4Ft L$. Thus $|D_B^+|=O(C^{1+3g}\log^3 C)=o(n)$ uniformly. Choose a uniform $k$-set from $P$. With probability tending to one, simultaneously for every $B$ it meets $D_B^+$ in $o(k)$ points. For instance the probability of at least $s=\lceil k/\log C\rceil$ hits for fixed $B$ is at most
$$
           \binom{k}{s}(|D_B^+|/|P|)^s=\exp(-\Omega(k)).
$$
There are only $\exp(O(C^g\log C))$ choices of $B$. Also the expected number of edges of (2) in the sample is $o(k)$ since $a+3\epsilon<1/2$. Remove one endpoint per sampled edge to obtain a request set $A$ of size $k-o(k)$ retaining the simultaneous bounds. Use (4) to get $S$.

### The same requests after the allocation stalls

Run the [allocation and restart argument](PartialRows.md#3-when-a-maximum-spreads-out) on $S$. For clarity, if the comparison fails, its proof gives these facts with one common $B$.

* The reserved outside points form $B$ with $|B|\le4Ft$. The reserved base points and processed owners form $D\subseteq S$ with $|D|\le3Ft$. Each $i\in S-D$ has a cover of size below $2L$ for blockers outside $S\cup N[B]$. Also $\alpha(G[S])=O(C^{(1+g)/2}\sqrt{\log C}+|D|)$.
* For each $b\in B$, fewer than $F$ owners have $L$ disjoint blockers wholly in $N(b)-S$. Otherwise the common safe neighbourhood permits the restart. Exclude these exceptional owners for all $b$ and also $D$, forming $E\subseteq S$ of size $O(C^{2g})=o(k)$.
* Each $i\in (S-E)\cap H$ has $\Omega(h)$ disjoint blocker pairs split across neighbourhoods of points of $B$, with both ends outside $S\cup B$. Indeed a maximal global list has at least $h/2$ members. Those touching $S$, $B$ or the restricted cover cost $o(h)$, and those wholly in some $N(b)$ cost at most $|B|L=o(h)$.

The first fact implies $S-D\subseteq D_B$. Outside $N[B]$ one need only add the neighbours in $S$ to the restricted cover, costing at most $\alpha(G[S])$ since $G[S]$ is triangle-free. The total is below $u$ eventually. Every member of $S-E$ also has bare degree at most $2L+|B|L$ by the first two facts, since there are no bare edges in $S$. Thus after dropping the $o(k)$ requests in $D_B^+$, the remaining $A_0$ misses $S-E$ and has no bare contact to it.

Take a maximal disjoint family of triangles on one request from $A_0$ and two points of $S-E$. Every such triangle has at least one high-price base endpoint by (4). If there are $j$ triangles, remove their $2j$ base points and $E$ from $S$, and insert all $|A_0|-j$ unused requests. The result is safe by maximality, independence and absence of bare contacts. Comparing with $C$ gives $3j\ge |A_0|-|E|$. Designate one high-price endpoint per triangle. Drop triangles with requests in $S$ if necessary, losing at most $|E|$.

At each designated endpoint choose a point of $B$ supplying $\Omega(h/|B|)$ split pairs. One $b$ is chosen by $\Omega(k/|B|)$ endpoints, and the requests avoid $N[B]$. Keep a sublist of size $\Theta(C^{a-g})$. Since $k=o(h/C^g)$, discarding all request points still leaves $\Omega(h/C^g)$ disjoint pairs at each owner. Greedily reserving a sufficiently small constant times $h/C^a$ per owner uses at most a small constant times $h/C^g$ points overall. This proves the simultaneous claim.

## 4. Regression and remaining issue

The [split control](PartialRows.md#4-a-control-for-the-split-triangles) fails the return test immediately. Removing a leaf and its neighbour permits the leaf to return to any remaining safe selection. This costs two, at most $M(C)-M(C-1)$ by disjoint union with one edge. In fact that control has rank exactly its number of owners plus its number of leaves, and order below twice this rank. Also its specified maximum consists of owners and leaves, and contains no edge at all. It cannot supply the simultaneous triangles in item 1 on that maximum.

The concentration alternative is excluded. In item 2 one endpoint of each pair lies in a safe neighbourhood. The opposite endpoints may still conflict with the chosen points or with one another. The common comparison itself would still need to be converted into an order gain. [Local checks](spread_requests.py) test the counting, compatibility, selection and leaf return. The argument is on paper.
