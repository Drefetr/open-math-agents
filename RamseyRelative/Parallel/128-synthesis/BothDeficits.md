# Paying against both deficits

[AdaptiveComparisons](AdaptiveComparisons.md) built the expensive selection from the planted blockers. Here we start with **two large selections** and retain most of their existing blockers. A small fraction of candidates receive enough additional blockers to cover even the complete loss of their previous lists. We pay for new vertices only at their actual contacts on the second selection.

This gives a simultaneous omission price above the sum of the two final deficits, and a positive margin over either deficit separately even after subtracting the inserted population. The distinction between those two statements matters. The comparison uses transversal prices. We give separate matching guarantees.

## 1. Statement

Let $G$ be four-clique-free of safe rank $C$. Safety and all blockers are frozen in $G$. Take disjoint safe sets $S_1,S_2$ of deficits at most $d=O(C^{1-\epsilon})$ for fixed $0<\epsilon<1$. Let $W$ outside both have size at least $\eta C^2/\log C$, for fixed $\eta>0$. Fix $0<\delta<\epsilon$ and write
$$
          f=\lfloor C^{1-\delta}\rfloor,\qquad
          g=\sqrt{\log C/\log\log C}.
$$
For all sufficiently large $C$ there are disjoint safe selections $V,E$ and an independent $X\subseteq W\cap V$ of size $f$. Up to interchanging the original sides, $V$ comes from the first by inserting $X$ at minimum cost, and $E$ from the second by adding reserved points from $W$ after omissions. Write $d_F=C-|F|$ and let $P$ denote the minimum number of points that must be omitted from $E$ to insert all of $X$. Then
$$
 \begin{aligned}
 d_V&=O(f\log C),& d_E&\le f/4,\\
 P&=\Omega(fg),&
 P-d_V-d_E&\ge f/2,\\
 P-d_V-f&=\Omega(f/\log C),&
 P-d_E-f&=\Omega(fg).
 \end{aligned}                                                       \tag{1}
$$

Each candidate has $\Omega(g)$ disjoint blockers on $E$, all lists disjoint, and the same holds on the first side before insertion. On each side prices add exactly over candidates, and every candidate costs at least as much on $E$ as on the original inserting side. There are $\Omega(f/\log C)$ records in the sense of AdaptiveComparisons. Each uses a first blocker in $E$ and a start in it belonging to an actual mixed forbidden clique on $E\cup(V-X)$. These whole reservations are disjoint. They are included in the construction and need not be added to the lower bound for $P$.

At the least failing cap such a starting pair exists with either side prescribed as an arbitrary maximum. Remove that maximum and take an intrinsic maximum in the remainder. For its positive deficit $d$ smaller-cap comparison and disjoint union give $M(d)<C$, hence $d=O(\sqrt{C\log C})$. The remainder outside both contains the required pool by Ramsey growth. Neither minimal markedness nor a cleared cut is needed.

## 2. A growing price without an independence preprint

We use only the finite [weighted pattern inequality](WeightedPatterns.md#1-finite-inequality), with the elementary independent fraction $1/(1+u)$ at average degree $u$ from the random ordering argument. For every fixed $\zeta>0$, fewer than $\zeta C^2/\log C$ outside candidates have insertion price at most $k=\lfloor c g\rfloor$ on a prescribed side of deficit at most $d$, for sufficiently small fixed $c>0$.

Indeed let $N$ count such candidates. Choose minimum deletion patterns of size at most $k$, so there are also at most $k$ marked entries. In that inequality take
$$
 r=\lceil K\log C\rceil,\quad b=k,\quad
 s=\lceil 8e^2k r^k\rceil,\quad
 L=s+1+\lceil4k\log C\rceil,\quad
 W_0=e(2kL)^k,\quad \gamma=1/W_0,\quad \rho=r^{1-k}.
$$
Choose $K>9/\zeta$ first. Then $\log W_0\le k^2\log r+O_K(k\log\log C)\le(\log C)/4$ for small $c$ and large $C$, and $\rho=C^{-o(1)}$. In particular $\gamma\rho C/r\ge1$. The inequality gives
$$
       \frac{rN}{3C}\le\frac{\gamma\rho N}{1+2\gamma\rho C/r}
                     \le C+rd\le 2C ,
$$
which proves the assertion. All blocker families consist of singletons and pairs, so the union of a maximal disjoint list is a transversal. Price greater than $k$ gives more than $k/2$ disjoint blockers. This argument sacrifices a factor $\sqrt{\log\log C}$ from the preprint-based marked threshold.

## 3. Constructing the reservations before choosing the direction

Let $A=\lceil K_1\log C\rceil$ with $K_1$ sufficiently large in terms of $\eta$. Restrict $W$ to points having at most $A$ neighbours on $S_1\cup S_2$ and price greater than $k$ on both. The contact budget is at most $2C^2$ by neighbourhood safety. Section 2 with $\zeta=\eta/8$ therefore leaves at least $\eta C^2/(2\log C)$ points.

We build $2f$ candidates with the following data. Each has $2A$ records with a distinguished blocker at the candidate and one start in it. For each side the start belongs to a mixed forbidden clique with points on that side and possibly another start in the record. Reserve the complete blockers of all starts used. Thus each record uses at most six pool points and four side points. Every pool point used comes from the restricted pool.

At each step exclude from that pool the closed neighbourhoods of all earlier candidates, their reserved points and **all their neighbours on the two prescribed sides**. This costs $O(fAC)=o(C^2/\log C)$. Thus

* the candidates are independent and have disjoint contact sets on the two sides;
* the reserved pool points and candidate of each group are anticomplete to those of every other group;
* new pool points cannot touch the original side contacts of earlier candidates.

For symmetry, we also need earlier reserved pool points to avoid the side contacts of later candidates. To ensure this last condition, exclude the neighbours of every side contact of every earlier reserved pool point as well. This costs at most $O(fA^2C)=o(C^2/\log C)$ since all reserved pool points satisfy the contact bound. In particular adding one group's points and deleting their side neighbours cannot damage another group's original price.

Here are details of the record selection. In the remaining pool some candidate has $L_0=\lfloor c_0 C/\log C\rfloor$ disjoint blockers wholly in the pool for small fixed $c_0>0$. Otherwise take maximal disjoint lists at all vertices and successively remove a vertex and its list points. The vertices taken are safe since the earliest vertex of any forbidden clique hits the rest through its list. More than $C(2L_0+1)$ pool points would give more than $C$ selected vertices.

Use one start per blocker of this candidate. They are safe in its neighbourhood. At each record, on both prescribed sides temporarily omit all candidate contacts so far and all previously reserved points. Each side now has deficit $d+O(fA)$ or less. Among the remaining starts at most that many can belong to no mixed forbidden clique with a given side, since all such starts can join it. There are at least $L_0-6A>2(d+O(fA))$ starts for large $C$. Take a start with a witness on both sides, reserve both whole witnesses and the whole blockers of the starts used, and remove these starts. This gives the promised $2A$ records. Future candidates avoid their prescribed witness points. This is the common-start argument of [AdaptiveComparisons](AdaptiveComparisons.md#2-the-finite-selection-test).

## 4. The two deficit accounts

Among the $2f$ candidates keep $f$ with the same weak direction of the price inequality. Call their set $X$ and the two sides $S,T$ so that $a_x=c_S(x)\le c_T(x)$ throughout $X$. Insert them on $S$ by deleting minimum transversals, forming $V$. The disjoint contact sets and independence give
$$
                        d_V=d_S+\sum_{x\in X}a_x-f.                 \tag{2}
$$
No prescribed witness on this side is lost, because all such witnesses avoid the candidates' contacts.

Reinforce any $m$ of these candidates. Take all their records and let $Q$ be the union of their reserved **pool** points. Then $|Q|\le12Am$. This set is safe, by neighbourhood safety within each group and anticompleteness across groups. Put
$$
 E=(T-N(Q))\cup Q,\qquad d_E\le d+12A^2m .                          \tag{3}
$$
This is safe and disjoint from $V$. The unreinforced candidates retain every old blocker on $T$ and see none of $Q$. Each reinforced candidate has at least $2A$ disjoint blockers on $Q$, even if every old blocker was destroyed. Since $a_x\le A$, it gains at least $A$ in price. The contacts on $E$ remain disjoint across candidates, so for every $Y\subseteq X$,
$$
               c_E(Y)\ge\sum_{x\in Y}a_x+A|Y\cap X_{\rm reinforced}|.
$$
The start and the witness on $S$ of every retained record lie in $E\cup(V-X)$. The second witness on $T$ need not survive and is not claimed.

Combining the accounts yields the finite bounds
$$
 P-d_V-f\ge Am-d_S,\qquad
 P-d_V-d_E\ge f+Am-d_S-d-12A^2m .                                 \tag{4}
$$
Take $m=\lfloor f/(96A^2)\rfloor$. Since $d=o(f/A)$, (3) gives $d_E\le f/4$ eventually, and $Am=\Omega(f/\log C)$. The natural prices give $P\ge kf$. This proves (1).

## 5. Boundary of the result

The raw payment beats the **sum** of the deficits. After removing the insertion credit $f$, it beats **either** deficit separately. The proof does not show $P>d_V+d_E+f$. In (4) each reinforced candidate earns a guaranteed $A$ but the bound for damage to the expensive side is $12A^2$. The matching lists certify many disjoint blockers, while the bound against the deficits uses the exact transversal price. These distinctions prevent interpreting the estimate as a gain of graph order. The remaining issue is whether the forced payments can be used in a common cap-preserving construction.

### Exact accounting control

Choose integers $a\ge2$ and $r\ge 2a+2$. In one module take two independent banks of $n=a+2r$ points each. Partition each into a part of size $a$ and $r$ parts of size two. Put in all cross edges except those between corresponding parts. Add one candidate $x$ seeing the two large parts, and $r$ points $z_i$, each seeing both parts of its own two-point index. Add all $xz_i$ edges and nothing else.

This graph is triangle-free. Its cap is $n$. With only one bank in use, every added vertex taken excludes at least one distinct point there. With both banks in use all bank points taken must have the same index, giving at most $2a+r+1\le n$ points in total. Each full bank attains the bound.

Use $f$ disjoint modules, the two unions of banks as $S,T$, and insert every $x$ on $S$. In $m$ modules replace the $2r$ small-part points of $T$ by their $r$ points $z_i$. The original price on either bank is $a$ per candidate. Each $z_i$ supplies an additional bare blocker, with a bare witness to a surviving first-bank point. Thus
$$
       d_V=(a-1)f,\qquad d_E=rm,\qquad P=af+rm.
$$
At $0<rm\le f/4$ the separate net margins are positive, yet $P-d_V-d_E-f=0$. Taking $r=4a$ gives the record count $2A$ with $A=2a$. This tests the final accounting only. It lies below Ramsey order and does not preclude better choices of the second selection.

[Checks](both_deficits.py) exercise the weighted parameter inequalities, contact protection, reinforcement and deficit accounting. This is a paper theorem.
