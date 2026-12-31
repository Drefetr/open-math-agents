# Recovering order from the density of independent transversals

A low-deficit cover by safe near-maxima must pass a joint test **after dropping any one of its sets**. In the remaining product the fraction of tuples forming an independent transversal must decay polynomially for a fixed number of sets. The bound still tends to zero for a slowly growing number of sets. Ramsey order forces the opposite for two factors. Consequently three such sets cannot cover, even when every pair has dense crossing contacts.

The proof combines a counting argument for rows with the order gain of [MatchedContacts](MatchedContacts.md). It works below the deficit threshold itself. It does not require any upper bound on the families above the threshold in [RestorationBand](RestorationBand.md).

## 1. Statement

Use a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at the least failing cap. Delete any $k\le C$ vertices to form $H_0$. Let $b$ be least with $M(b)>k$, where $M$ is triangle-free Ramsey order. Safety excludes bare edges and triangles in the specified graph. Put $d(T)=C-|T|$.

Take $q+1$ safe sets $A_0,\ldots,A_q$ of $H_0$ with $q\ge1$. Allow $8^q\le\sqrt{\log C}$ and require $\sum_{i=0}^q d(A_i)=o(C/\log C)$. In particular any fixed number of sets is allowed. Suppose every inclusion-maximal safe $T$ of $H_0$ with $d(T)<b$ satisfies
$$
                          |A_i-T|\le d(T)                         \tag{1}
$$
for some $i$. This extends to all safe sets of that deficit range by maximal extension. For a list of sets write $\rho$ for the probability that one independent uniform draw from each gives distinct pairwise nonadjacent points of $H_0$.

For sufficiently large $C$, **every** omission of one index leaves
$$
                    \rho < C^{-1/(8\cdot 8^q)}.                   \tag{2}
$$
In particular when $q=2$ the cover is impossible. Thus any three prescribed sets as above admit one maximal $T$ with $d(T)<b$ and $|A_i-T|>d(T)$ for all three. The result allows repetitions and overlaps. The constant in (2) is chosen for convenience.

## 2. Counting entire rows

Here is a finite product estimate. In a graph take $q$ triangle-free sets of size at least $N$. For each set take $r\ge2$ independent uniform draws with replacement, independently across sets. Let $P$ be the probability that all $rq$ points together are distinct and independent. Put $D=\binom{r+1}{2}$, $c=1/(2\binom Dr)$ and $E=1+r+\cdots+r^{q-1}$. Then
$$
                  P\ge c^E\rho^{r^q}-2DrE/N.                     \tag{3}
$$

Indeed, expand one coordinate at a time from one draw to $r$ draws. Condition on all other coordinates. If they are valid, let $u$ be the fraction of admissible single points, and otherwise put $u=0$. For at least $D$ admissible points a uniform $D$-subset contains an independent $r$-set. This elementary bound follows by induction on $r$, taking the neighbourhood of a vertex of degree at least $r$, or deleting a closed neighbourhood of size at most $r$. A uniform $r$-subset is therefore independent with probability at least $1/\binom Dr$. For at least $2D$ points, sampling with replacement gives distinct points with probability at least $1-\binom r2/(2D)>1/2$. Thus the new probability is at least $c(\max(0,\mathbb E u-2D/N))^r$ by convexity.

At each expansion subtract at most $2Dr/N$ from the ideal map $x\mapsto cx^r$ on $[0,1]$, which is $r$-Lipschitz. This proves (3) without propagating a cutoff through a power.

### From the count to simultaneous rows

Let $Q$ be triangle-free of order $m\le 2C$ and independence at most $b=O(\sqrt{C\log C})$. Assume $N\ge C/2$, $r=8$, $8^q\le\sqrt{\log C}$ and $P\ge C^{-1/5}$. Process the sites in any order. At each site sample a whole row conditioned on its validity and on avoiding the rows of earlier neighbours. Before conditioning the latter exclusions cost at most $(rq)^2 b/N$, since $\Delta(Q)\le b$. The conditioning event has probability at least $P/2$ for every history.

With positive probability, in each factor the union of the points drawn by any $j\le b$ sites has size at least $j$. Indeed for a fixed list of $j$ sites and $j-1$ points in that factor, the chance of staying in those points is at most
$$
                  \left[\frac2P\left(\frac{j-1}N\right)^8\right]^j.
$$
This follows by conditioning successively, regardless of omitted intermediate sites. Sum over the factors, sites and subsets of points. For factor sizes at most $C$ the sum is at most
$$
       q\sum_{j=1}^b\left[4 C^{2+1/5}(b/N)^8\right]^j=o(1).
$$
All rows are independent and adjacent rows disjoint. This argument tolerates high edge density between factors. The probability paid once per row is for **all** its compatibility requirements together.

## 3. Funding the omitted index

Relabel the omitted index as zero. Assume (2) fails. Delete $b$ arbitrary points of $A_0$ from $H_0$, obtaining $H$. Any safe set there is safe in $H_0$, so at deficit below $b$ it satisfies (1) for some surviving index $i\ge1$.

Choose $b$ independent labels $X$ outside all sets in $H$. Each label must have a blocker on every surviving set, using only points still present, with the blockers on each set disjoint across labels. A blocker is a bare neighbour or a pair completing a triangle. We can also require each label to have at most $K(q+1)\log C$ neighbours on the union of the sets.

Here are the supply details. By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $n=\Omega(C^2/\log C)$ and $b=O(\sqrt{C\log C})$. Total incidence on the union is at most $(q+1)C^2$ since every neighbourhood is safe. Thus the degree cutoff retains at least half the graph for a suitable constant. In each surviving set remove the deletion and previously used blocker points for that set. The remaining safe subset in $H_0$ has deficit at most $d(A_i)+3b$. Outside it, vertices lacking a blocker in $H_0$ have independence at most this deficit, since independent vertices individually compatible with the subset can all join it. Greedy colouring bounds their number by $(C+1)(d(A_i)+3b)$. Summing over all indices still costs $o(n)$ by the total deficit assumption. The earlier labels and their neighbours exclude at most $b(C+1)=o(n)$ more. Thus the greedy choice succeeds throughout. The chosen blockers persist in $H$.

For each surviving index use the factor $B_i=(A_i\cap V(H))-N_H(X)$. This removes only $O((q+1)b\log C)$ points per set, including all blocker points. Coupling a uniform draw before and after restriction shows the new transversal density is at least $\rho-O(q(q+1)b\log C/C)\ge\rho/2$. The induced edges on the factors are unchanged. Since $c^E 2^{-8^q}=C^{-o(1)}$, (3) gives $P\ge C^{-1/5}$ for large $C$.

Take $Q$ of order $M(b)$ and independence $b$. Its order is at most $k+b+1$ by deleting a closed neighbourhood from a triangle-free extremizer. Use the simultaneous rows just proved. Match the $b$ labels to $b$ independent sites. For each matched pair $x,y$ add $xy$ and a new point adjacent exactly to $N_H(x)\cup N_Q(y)$. Keep the row contacts between sites and their drawn points.

The [matched-site proof](MatchedContacts.md#1-the-finite-construction) applies because the rows avoid $X$ and its neighbourhood. In detail the matched sites and labels are each independent, and the only internal edges of a new point's neighbourhood lie in $N_H(x)$ with tip $x$. No four-clique occurs. Template, row and matched edges stay bare, as do the new point's edges to $N_Q(y)$ and copies of old bare contacts at $x$. For each selected new point restore $x$ if absent, otherwise count $y$ as an additional site. The restored old set $T$ is safe by the copied blockers and independence of $X$. The counted sites form an independent set $J$ by the bare contacts and independence of matched sites. The original selection has size $|T|+|J|$.

If $|J|>d(T)$, choose the index in (1) **after** this decoding. Actual sites force at least their number of distinct omissions from that factor by row expansion. Additional sites force one more omission each by their disjoint blockers on this same set, outside the rows. Thus $|A_i-T|\ge |J|$, impossible. The order is $n-k-b+M(b)+b>n$. This proves (2).

## 4. Ramsey order supplies two factors

For any two of the original sets $A,B$, all but $o(n)$ points outside $A\cup B$ have a neighbour on $A$ in $H_0$, by the same inactive-vertex argument. Thus
$$
 \sum_{x\in A}|N_{H_0}(x)-B|=\Omega(C^2/\log C).
$$
Since degrees are at most $C$, the number of distinct nonadjacent ordered pairs across $A,B$ is at least
$$
 \sum_{x\in A}|N_{H_0}(x)-B|-|A|(C-|B|+1)
                  =\Omega(C^2/\log C).
$$
Consequently $\rho=\Omega(1/\log C)$ for two factors, contradicting (2) when the original list has three sets.

For longer lists, pairwise counts do not by themselves give the joint density. The surviving obstruction must suppress independent transversals on **every** one-index omission despite all these pairwise supplies. We have not excluded that obstruction or proved the full comparison. These are symbolic paper proofs. [Checks](transversal_rows.py) test the product estimate, the simultaneous expansion and the decoded output.
