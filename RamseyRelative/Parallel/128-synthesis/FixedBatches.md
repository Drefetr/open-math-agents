# Fixing the groups before the near-maximum and paying across rounds

The groups in [JointSupports §3](JointSupports.md) were assembled after the blocking witnesses were known. Here a single partition works for **every** eligible selection and every small veto on that opening. This includes disjoint tips for edges between different blockers inside each selected group. In fact almost every balanced random partition works. The opening can be repeated on disjoint vertices, with only one preliminary deletion budget across all rounds.

## 1. The paid statement

Use a four-clique-free graph $G$ of safe cap $C$ and order $n>M(C)$ at a least failing cap. Safety forbids triangles and bare edges. Write $M(c)$ for the largest triangle-free order at independence at most $c$. By [RainbowReturns §3](RainbowReturns.md) we have $n=\Theta(C^2/\log C)$, maximum degree at most $C$ and
$$
            n-M(C-j)> M(j)\qquad (1\le j\le C).
$$
All constants below can depend on fixed $\delta>0$. Put $l=\log C$. Take any integer $2\le a\le C^{1/7}$. For sufficiently large $C$ use
$$
 p=\Theta(C/l)\quad(a\mid p),\qquad b=p/a,\qquad j=\lfloor b/16\rfloor.
$$
We can perform at least
$$
 R=\left\lfloor c C/(a^2 l^3)\right\rfloor
$$
rounds. In each, request any region of at least $\delta n$ original vertices, even after seeing earlier rounds. We choose $p$ fresh independent pivots $P$ there and partition them into $b$ groups of size $a$. After the partition is fixed, allow any additional veto of at most
$$
             k=\lfloor c C/(a^4 l^7)\rfloor
$$
remaining nonpivots. In the induced remainder after all payments, pivots and vetoes there exists an intrinsic safe selection $T$ of size at least $C-j+1$. **Every such selection** admits at least
$$
             q=\lfloor c C/(a^6 l^7)\rfloor                          \tag{1}
$$
whole groups with disjoint full supports, in the following sense.

* Every pivot of each selected group is blocked by an originally bare neighbour in $T$ or by a pair in $T$ forming a triangle with it in $G$.
* The group's witness consists of those blocker points. Its support adds a surviving tip outside $T$ for every edge of the witness, including edges between different blockers.
* Supports are disjoint between groups. Each witness remains intrinsically safe even in its own induced support. Every pivot of that group is still blocked against that witness under the original constraints.

The successful groups can depend on $T$. All chosen pivots, entire selections and extra supporting tips are disjoint between rounds. The remaining graph changes at each round. For fixed $a$ this forces $\Omega(C^2/l^{10})$ disjoint full certificates within $\Omega(C/l^3)$ disjoint near-maxima. A partition need not consist of adjacent pairs or prescribed diamonds. Its members are independent.

## 2. One running bill

Fix small $\lambda>0$, $\rho=\lambda/C$, and $p=a\lfloor\delta n\rho/(8a)\rfloor$. Put
$$
   y=\lfloor\min(\delta n/8,M(j)/4)\rfloor,\qquad B=4nC/y.
$$
Uniformly $y=\Theta(C^2/(a^2 l^3))$ and $B=\Theta(a^2 C l^2)$. Before every round prepay as in [JointSupports §2](JointSupports.md#2-two-bounds-for-the-same-set-of-lost-tips) with singleton blocks. In the current graph denote each edge's set of common neighbours by $L_e$. Whenever more than $B(r+1)^2|U|$ edges meet $U$ in a tip and have exactly $r\ge0$ tips outside $U$, delete $U$ and recompute.

The **sum** of these payments is at most $y$. Each charge $1/(r+1)^2$ to a surviving edge leaves it with $r$ tips, and subsequent charges must strictly decrease $r$. Taking away past selections, vetoes, pivots and certificate tips only decreases the lists further. So the total charge is at most $nC$. In particular we do not restart the potential at a later round.

At the end of each round remove all $p$ pivots, vetoes, one whole eligible $T$ and the tips of $q$ certificates. This costs at most $p+k+C+a^2q\le 3C$, since the witness has at most $2a$ points and is triangle-free. Choose $c$ small enough that $3CR\le y$. Thus at every step the total physical deletion is at most $2y<M(j)$ and each requested region still has at least $\delta n/2$ vertices. Absence of a $T$ at any round is an actual smaller-cap contradiction on the current induced graph.

## 3. Controlling paths through lost edges

Freeze the current prepaid graph $K$. Put
$$
    L=\lceil 10\log n\rceil,\qquad
    h=\left\lfloor\frac{\eta p^2}{a^2 L^2 B}\right\rfloor,\qquad
    m=\lfloor h/(16\log n)\rfloor,
$$
with a sufficiently small constant $\eta>0$. Thus $h=\Theta(C/(a^4 l^6))$, $h\gg\log n$, $h=o(b)$ and $k+a^2q\le m$ by reducing $c$.

There is an independent $P$ of size $p$ in the requested remainder with $|N_K(v)\cap P|\le L$ for every vertex. Simultaneously, for every $U\subseteq K-P$ of size at most $m$ the edges
$$
        L_e\cap U\ne\varnothing,\qquad L_e\subseteq U\cup P           \tag{2}
$$
number at most $5Bh$ and involve fewer than $b/16$ pivots as tips.

For clarity, sample vertices of the requested remainder independently at rate $\rho$. With high probability the neighbourhood bound holds by a binomial tail $n(e C\rho/L)^L=o(1)$. The sample has mean at least $4p$, and the expected internal edge count is at most $nC\rho^2/2<p/2$ for small $\lambda$. With positive probability we can thin to $p$ independent points after the following high-probability tests.

Use the absorption argument of JointSupports starting at any $U$ of size at most $m$. Absorb all $r\ge2$ remaining tips of an edge meeting the current set in a tip whenever all remaining tips were sampled. Up to first reaching $h$, the total probability weight of abstract extensions, multiplied by $\exp(r)$ per step, has factor at most
$$
               Bh\sum_{r\ge2}(r+1)^2(e\rho)^r=o(1).
$$
Batches in a fixed sequence are disjoint. The bound $n^{m+1}\exp(m-h)=o(1)$ therefore excludes every crossing. At termination the edges of (2) have zero or one tip outside the terminal set, giving $5Bh$. For each possible terminal set of size below $h$, the at most $4Bh$ possible sole outside tips include at least $b/32$ sampled points with probability at most $(128e\rho Bh/b)^{b/32}$. Here $\rho Bh/b=O(\rho p/(aL^2))=o(1)$ and $h\log n=o(b)$. A union bound and the at most $h$ absorbed points give the stated pivot bound. The tests pass to subsets of the sample for (2), counting only sampled tips outside the starting set before thinning.

For each $U$ make a graph $J_U$ on $P$. Join distinct $x,y$ if some edge $uv$ in (2) outside $P$ gives a path $xuvy$ in $K$. We include all paths, irrespective of the actual blocker choices. Thus
$$
              e(J_U)\le 5Bh L^2\le 5\eta p^2/a^2.                  \tag{3}
$$
This step controls the incidental obstruction of JointSupports without learning the selection.

## 4. A partition simultaneous over the entire bill

Uniformly permute $P$ into $b$ groups of size $a$. For a fixed $U$, if at least $s=\lceil b/8\rceil$ groups contain an edge of $J_U$, choose $s$ such slots. Expose the groups in those slots sequentially. At each exposure at least $p/2$ vertices remain, so by (3) the conditional probability of an internal edge is at most
$$
          \binom a2\, e(J_U)/\binom{\lfloor p/2\rfloor}2
                   \le 40\eta .
$$
Thus the failure probability over **all** $U$ is at most
$$
              n^{m+1}\binom bs (40\eta)^s=\exp(-\Omega(b))          \tag{4}
$$
for small $\eta$, since $m\log n=o(b)$. This leaves a partition fixed before the veto, witness or supporting tips are known. Even an arbitrary distribution on balanced partitions whose point probabilities are at most $\exp(o(b))$ times uniform gives success with high probability.

## 5. Why a failed packing pays

Take the veto $Z$ and any intrinsic $T$ in $K-(P\cup Z)$ at the required size. Greedily pack whole groups with full supports. Let $Q$ be used points in $T$ and $D$ the used tips. Before $q$ groups we have $|Q|\le2aq$, $|D|\le a^2q$. Set $U=Z\cup D$. Every edge of $T$ losing all surviving tips on avoidance of $D$ satisfies (2), since it had a surviving tip before avoidance.

At most $j-1+|Q|$ pivots can be individually inserted against $T-Q$ in $G$. Otherwise independence inserts them together, exceeding $C$. Skip their groups, the used groups, the groups containing a pivot tipping (2), and those containing an edge of $J_U$. The number skipped is at most
$$
               j-1+2aq+q+b/16+\lceil b/8\rceil < b.
$$
In a remaining group pick any blocker per pivot against $T-Q$. A lost edge inside a blocker would have the pivot as a tip. A lost edge between different blockers would give the path defining $J_U$. Hence every edge in this witness still has a tip outside $D$. All are outside $T$ by triangle exclusion. This extends the packing.

Consequently if no such packing exists on any eligible selection, the current induced graph has cap at most $C-j$ at strictly greater order than $M(C-j)$. This conclusion uses the paid bill in §2. A small tip set that blocks only one selection would not suffice.

## 6. Scope

On the four-cycle control in [JointSupports §4](JointSupports.md#4-the-remaining-obstruction-for-prescribed-blocks), replace the prescribed adjacent pairs by the independent pivots $x_i$ alone. The obstruction disappears. More generally take independent pivots $x_i,y_i$ with unique bare contacts $x_i u_i,y_i v_i$ and the supported edges $u_i v_i$ all tipped only by $z$. Grouping $x_i,y_i$ together forces every certificate through $z$ on the selection of all $u_i,v_i$. A derangement pairing $x_i$ with $y_{\pi(i)}$ needs no tip there. This illustrates why uniformity over selections differs from uniformity over partitions.

The surviving case supplies these batches at every round. The proof does not make one partition work across different openings and does not yet rule out the batches in a first failure. [Finite checks](fixed_batches.py) compare the path screen with actual surviving supports and test the partition estimate and running charges.
