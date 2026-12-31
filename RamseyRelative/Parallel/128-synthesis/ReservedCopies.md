# Paying for many sets with a smaller Ramsey template

[MatchedContacts](MatchedContacts.md) paid for deleting one of two sets. Here the number of sets can grow polynomially, and there is **no restriction on edges or overlap between sets**. We reserve part of the rank for a disjoint triangle-free graph. The remaining order bill is paid by independent copies of exterior vertices. Each copied label has a separate actual blocker on every set.

The result is a conditional order gain. At the tight opening, if all small deficits are covered, failure forces exponentially many separated **uncovered** selections at one larger deficit. We can place this deficit below $C^{1/2+\epsilon}$ for any fixed $\epsilon>0$ by varying the split. [ConditionalDepth](ConditionalDepth.md) sampled copies for the full opening bill. The smaller bill here controls the upper endpoint deterministically.

## 1. A finite test

Let $G$ be four-clique-free of safe cap $C$. Delete $k$ points to obtain $H$ and freeze the forbidden cliques (bare edges and triangles) of $H$. Write $d(S)=C-|S|$ for safe selections there. Fix sets $A_1,\ldots,A_q$ in $H$, integers $r,h\ge0$, and a common deletion $Z$ in $H$ with
$$
                     |Z\cap A_i|\ge r+h \quad(1\le i\le q).
$$
Call $S$ covered if $|A_i-S|\le d(S)+h$ for some $i$. Put $M(0)=0$ and let $M(r)$ be the largest triangle-free order of independence number at most $r$. Define
$$
       p=k+|Z|+1-M(r),\qquad u(S)=d(S)+|S\cap Z|-r+1 .
$$
Assume $p>0$. Take $p$ distinct labels $X$ outside $Z$ and all the $A_i$. For each $i$ and $x\in X$ require a blocker of $x$ inside $A_i-Z$, either a bare singleton or the other pair of a triangle. Within each $i$ require disjoint blockers across the labels. Different sets can reuse points. The labels need not be independent.

**Recovery.** If every uncovered inclusion-maximal safe $S$ of $H$ satisfies
$$
                            |X\cap S|<u(S),                         \tag{1}
$$
there is a four-clique-free graph of order $|G|+1$ and cap at most $C$.

Take $H-Z$, double each sampled vertex by an independent twin with complete adjacency over old edges, and adjoin a disjoint triangle-free extremizer of cap $r$. Positive fibres preserve bare edges and triangles under projection to $H-Z$ and no four-clique is created. The support of a safe selection in the doubled graph is intrinsically safe in $H-Z$, hence safe in $H$. Extend it to a maximal $S$ in that same $H$. Counting even all possible copies gives an upper bound
$$
                     |S|-|S\cap Z|+|X\cap S|+r .
$$
For a covered $S$ the deleted points and the disjoint blockers of labels present in $S$ give
$$
 d(S)+h\ \ge\ |A_i-S|
       \ \ge\ r+h-|S\cap Z|+|X\cap S|.
$$
So the upper bound is at most $C$. For uncovered $S$ use (1). The order is exact by the choice of $p$. In particular no simultaneous extension of different selections is used.

If $p\le0$, use no copies and the same argument with $X=\varnothing$ provided (1) holds, restricting the disjoint template if necessary. For $r=b$ at $k=M(b)-1$ and $q$ disjoint sets with $h=0$, deleting $b$ points per set requires $qb$ copies. What matters above deficit $b-1$ is how many of them occur together.

## 2. An adaptive sampling certificate

Suppose each step has at least $N$ eligible labels, for **every** history of the previous choices, and choose uniformly among eligible labels. For every fixed set $D$ and integer $1\le j\le p$,
$$
       \Pr(|X\cap D|\ge j)\le {p\choose j}(|D|/N)^j.               \tag{2}
$$
Condition successively at any $j$ prescribed positions and take a union bound. This uses no independence of draws.

Fix a region $W$ containing all sampled labels. Suppose $u(S)>0$ for all uncovered maximal selections. At each $1\le u\le p$ cover the traces $S\cap W$ of uncovered maximal selections with $u(S)=u$ by $F_u$ balls of symmetric-difference radius $s_u<u$ with representatives in the family. Then at maximum order $L(C)$ necessarily
$$
                  1\le\sum_{u=1}^p F_u {p\choose u-s_u}
                              (C/N)^{u-s_u}.                      \tag{3}
$$
Indeed if (1) fails, the representative contains at least $u-s_u$ sampled labels. A strict reverse inequality gives a common selection satisfying (1) and hence the order gain.

**Supply bound.** Suppose $A_i$ are safe in $H$ with $C-|A_i|\le a$. At step $j+1$ remove $Z$ and the earlier reserved blocker points from each set separately. The remaining part has deficit at most $a+|Z|+2j$. The outside vertices having no blocker there have independence number at most this deficit, since any independent subset of them can join the remaining part. As every neighbourhood of $H$ is safe, greedy colouring bounds their number by $(C+1)(a+|Z|+2j)$. Thus on any prescribed region $W$ one can use
$$
 N=|W|-|Z|-qC-p-q(C+1)(a+|Z|+2p)                                 \tag{4}
$$
when positive. Pick any one available blocker per set at each step. This estimate also works if the sets are originally safe in $G$ and use original blockers, since any recorded forbidden clique surviving the deletions remains forbidden. For smaller sets (2)–(3) still apply with any verified supply.

## 3. The tight opening

Take $G$ of maximum order $n=L(C)>M(C)$ at the least failing cap. Delete any $k\le C$ points. Put $b=\min\{j:M(j)>k\}$ and choose an integer $1\le g\le b$. Suppose $q\ge1$ safe sets $A_i$ of deficits at most $b$ cover all maximal safe selections in $H$ of deficit below $b$, at allowance $h$. Choose
$$
             r=b-g,\qquad |Z|\le q(r+h)
$$
by taking the union of $r+h$ arbitrary points per set. Assume $p\le C^{1-\delta}$ for fixed $\delta>0$, $q(C+1)(b+|Z|+2p)=o(n)$ and $qC=o(n)$. These bounds hold in the concrete range below. We have $p>0$ since $M(r)\le k$.

In every prescribed region $W$ of size at least $\eta n$ for fixed $\eta>0$, there is a single pair of integers $d,z$ with
$$
       b\le d\le r+p-1,\qquad u=d+z-r+1\in[g+1,p]
$$
and a family of at least
$$
                         \exp(\Omega_\delta(u\log C))              \tag{5}
$$
inclusion-maximal intrinsic safe selections of $H$, each of deficit $d$, each meeting $Z$ in exactly $z$ points, and each missing **more than $d+h$ points of every $A_i$**. Their traces in $W$ are pairwise separated by more than $u/4$ in symmetric difference.

Indeed (4) is $\Omega_\eta(C^2/\log C)$ by [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). Apply (3) with $s_u=\lfloor u/4\rfloor$, using maximal separated lists separately for each $(d,z)$ and summing their sizes for each $u$. All nonempty terms have $u\ge g+1$. For $j=u-s_u$ the probability factor is at most $(epC/(jN))^j\le C^{-\delta u/3}$ for large $C$. For each $u$ there are at most $u$ pairs since $d\ge b$ and $z\ge0$. If every list had fewer than $C^{\delta u/6}$ members, the sum would be at most $\sum_{u\ge1}u C^{-\delta u/6}=o(1)$. This proves (5), including bounded $g$ with polynomial rather than exponential size in $C$ when $u$ is bounded.

### An explicit tradeoff

For $k=C$ take any fixed $0<\epsilon<1/4$, $1\le q\le C^\epsilon$, $0\le h\le b$, and $g=\lfloor C^\epsilon\rfloor$. Then $b=\Theta(\sqrt{C\log C})$. The elementary bound $M(j)-M(j-1)\le j+1$ follows by deleting a vertex and its neighbours in a triangle-free extremizer. Consequently
$$
 p\le q(b+h)+g(b+1)=O(C^{1/2+\epsilon}\sqrt{\log C}).
$$
Here $k+1\le M(b)$, and (4) loses $O(C^{3/2+2\epsilon}\sqrt{\log C})=o(n)$. Thus either the proposed cover already misses a maximal trace of deficit below $b$, or (5) forces at least $\exp(\Omega_\epsilon(C^\epsilon\log C))$ separated escaping maximal selections **at one deficit between $b$ and $O(C^{1/2+\epsilon}\sqrt{\log C})$**. The word maximal always refers to inclusion in the original remainder $H$.

In particular a greedy choice of previously uncovered small-deficit representatives either gives more than $\lfloor C^\epsilon\rfloor$ such representatives, each missing more than its own deficit plus $h$ from every earlier one, or gives the stated exponential family. No common-owner assumption is made on the representatives.

## 4. Scope

The construction avoids any condition on edges between the sets. Unlike the [matched-site construction](MatchedContacts.md), it must test higher deficits even if two sets cover the low ones. The new restriction is the size and separation of a family escaping *all* the sets at a controlled depth. We have no general upper bound excluding that family, and a list of small blocker sets may lack the simultaneous supply (4). These are paper arguments. [Checks](reserved_copies.py) verify projection, the deletion and blocker charges, and the adaptive sampling estimate.
