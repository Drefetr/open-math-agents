# Prescribed active batches on disjoint near-maxima

[PrescribedBatches](PrescribedBatches.md) could force polynomial batches by clearing all their neighbours, or keep copy activity for batches chosen adaptively. Here we assign the batches to **different near-maxima chosen before the partition**. The cost per prescribed label falls from a power of $C$ to $O(\log C)$ for large polynomial batches. All selected sets are disjoint, and all the complete clique witnesses can be reserved disjointly as well.

The multiplier matters. This gives activity even if only a single prescribed batch receives copies. It does not give activity at unit multiplier. In fact there is an independent reason to avoid the logarithmic multiplier on the entire sample, proved in Section 5.

## 1. Finite assignment

Use a four-clique-free graph $G$ of safe cap $C$ and order $n>M(C)$ at the least failing cap. Here $M(j)$ is the largest order of a triangle-free graph with independence number at most $j$. Put $M(0)=0$. Delete any common veto $Y$ and work in $H=G-Y$, recomputing the forbidden bare edges and triangles. Fix $m$ labels $I$ in $H$. Write $L$ for an upper bound on the number of label neighbours at any vertex.

Let $0\le d<C$ and $Q\ge1$ satisfy
$$
       |Y|+m+(Q-1)(C-d)<n-M(C-d-1).                              \tag{1}
$$
We can take disjoint sets $T_1,\ldots,T_Q$ of size $C-d$ outside $I$, each safe in $H$. Indeed remove $I$ and all earlier sets. By (1) the remaining order exceeds $M(C-d-1)$. Smaller-cap comparison gives the required intrinsic selection, which stays safe in $H$.

For $i\in I$ write
$$
       w_i=Q^{-1}\sum_j |N_H(i)\cap T_j|,\qquad
       \sum_{i\in I} w_i\le (C-d)L.                               \tag{2}
$$
For **any** list of at most $Q/2$ disjoint nonempty $H$-safe batches $P\subseteq I$ assign different indices $j(P)$ with
$$
        |N_H(P)\cap T_{j(P)}|\le 2\sum_{i\in P}w_i .
$$
At least half the indices meet the bound by averaging, even at zero weight. Assign greedily. Set
$$
 U_P=T_{j(P)}-N_H(P),\qquad S_P=P\cup U_P.
$$
The $S_P$ are pairwise disjoint, safe in $H$, and each meets $I$ exactly in $P$. For **every** $X\subseteq P$, $U_P\cup X$ is safe and
$$
             C-|U_P\cup X|\le d+2\sum_{i\in P}w_i-|X|.             \tag{3}
$$
Thus giving just $X$ another $h$ independent twins per point, with complete adjacency over original edges of $H$, exceeds the cap whenever $(h+1)|X|>d+2\sum_{i\in P}w_i$. The witness lifts because every selected supported pair retains its tip in a positive blow-up. This is a test on the actual remainder, even if the order of this particular output is too small to give a gain.

The union of all $S_P$ need not be safe. Equation (3) holds separately on the same assigned sets. In particular for an independent $P$, the payoff for each $X$ uses no other label. One may also restore the contacts discarded for $P-X$ by trimming $T_{j(P)}$ only against $X$.

## 2. Keeping all the route witnesses separate

Suppose each label has a list of $r$ disjoint blockers in $H$ outside $I\cup\bigcup_jT_j$. A blocker is the rest of a forbidden clique containing the label. Distinct lists can overlap. Each point occurs on at most $L$ lists by adjacency. Put $s=\max |P|$, $D=\max_P(C-|U_P|)$ and $H_m=\sum_{j=1}^m1/j$. For $b\ge1$ assume
$$
                  r\ge D+5bs+5bL H_m.                            \tag{4}
$$
Every label in each assigned batch then gets $b$ routes $i,x,y$, with $x$ in a listed blocker and $y\in U_P$. Reserve the complete mixed forbidden clique containing $x,y$ and a whole blocker for each of its points outside $U_P$. These reservations are disjoint across all routes, avoid the labels, and miss every other selected set. The guarantees persist for $X\subseteq P$ on keeping the routes of the labels in $X$.

**Proof.** Serve one label at a time, even within a batch. Always serve the label with the most blockers already touched by reservations. Each step reserves at most $5b$ points so increases the total damage to pending lists by at most $5bL$. By [the scheduling inequality](PrescribedBatches.md#3-serving-the-most-depleted-batch-first) each label starts with at most $5bL H_m$ damaged blockers. In brief, removing the largest score bounds the new top $j$ average by the old top $j+1$ average, and further damage adds at most $5bL/j$.

Choose one point of each intact blocker at $i$ to form $R$. It lies in $N_H(i)$, an $H$-safe set. Only reservations of this same batch can touch $U_P$, costing at most $5b(s-1)$ points. Thus $R$ and the unused part of $U_P$ together have size at least $C+5b$. Every forbidden clique in the union is mixed. Reserve any such clique and the corresponding blockers of its points in $R$. This costs at most five points since at most two lie in $R$. Continue on the unused points with conflicts frozen in $H$. Fewer than $b$ steps leave more than $C$ points, so the next clique exists. Disjointness of the blockers within this list and avoidance of all $T_j$ ensure that no reservation is reused. The inductive cost bound follows. Unlike the batch scheduling in PrescribedBatches the term for damage to other lists has **no factor $s$**.

## 3. Polynomial application with a common veto

Fix positive exponents
$$
       0<\rho<1,\qquad (2+\rho)/3\le\sigma<1,\qquad
       0<\beta<1-\sigma.
$$
Take $m=\lceil C^{1+\rho}\rceil$, $s=\lfloor C^\sigma\rfloor$, $b=\lfloor C^\beta\rfloor$ and $Q=\lceil 4m/s\rceil$. Fix a region of order at least $\eta n$ for fixed $\eta>0$. For sufficiently large $C$ we can choose $I$ of size $m$ there with the following uniform guarantee.

For **every** veto $Y$ outside $I$ of size at most $Q C$, choose the sets $T_j$ in $H$ before seeing the batches. Fix any $\epsilon>0$. For every disjoint family of $H$-safe batches of sizes in $[s/2,s]$, all but at most $\epsilon m$ labels in those batches belong to batches which, **in their entirety**, have disjoint selections satisfying (3) and
$$
                    C-|U_P|\le K_{\eta,\epsilon}\, |P|\log C.     \tag{5}
$$
Furthermore all but $o(m)$ labels in those successful batches receive the full routes of Section 2. A label lacking routes still occurs in its assigned selection. Constants can depend on the fixed exponents. One can instead set aside at most $\epsilon m$ exceptional labels **before** the batches are named and guarantee both conclusions without exceptions on the remaining labels.

Consequently a single integer multiplier $h=O_{\eta,\epsilon}(\log C)$ suffices for **all** subcollections of size at least half a successful batch on the same trimmed selection. Take $h=\lceil 2K_{\eta,\epsilon}\log C\rceil$. Each test copies only its own subcollection. The veto can exceed the total number of extra copies even if all $m$ labels were copied at this multiplier, since $QC/(m\log C)\to\infty$.

**Proof.** Take exactly the candidate sampling and lists from [PrescribedBatches, Section 4](PrescribedBatches.md#4-polynomial-scales-in-the-original-graph), which use [MixedConflicts](MixedConflicts.md) and classical Ramsey growth. The sample step there requires only $\rho<1$. It gives $L=O_\eta(C^\rho\log C)$ and original disjoint lists per label of length $r_0=\Omega_\eta(C/\log\log C)$ outside $I$. Each point has at most $L$ neighbours in the sample, including when that point itself is a label. This construction uses no external four-clique-free independence estimate.

Choose $d=\lceil K\sqrt{QC\log C}\rceil$ for a sufficiently large constant. Then (1) holds by $n-M(C-d-1)>M(d+1)$ from disjoint union and [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). Indeed $m=o(QC)$ and $d=O(s\sqrt{\log C})=o(C)$ by $3\sigma\ge 2+\rho$. The total weight in (2) is $O_\eta(m\log C)$. Discard entire batches with mean weight above a sufficiently large constant times $\log C$. The total discarded size is at most $\epsilon m$ and the remaining batches satisfy (5) by assignment. There are at most $2m/s\le Q/2$ batches.

Drop from each list every blocker meeting $Y$ or any $T_j$. Surviving original bare edges and triangles remain conflicts in $H$. The number of labels losing half their list or more is at most
$$
                 2L(|Y|+QC)/r_0=o(m)
$$
because $Q=O(C^{1+\rho-\sigma})$ and $\sigma>\rho$. Apply Section 2 to the remaining labels only, keeping all selected sets unchanged. With $r=\lfloor r_0/2\rfloor$, (4) holds since $D=O(s\log C)$, $\sigma+\beta<1$ and $\rho+\beta<1$. For the advance exception version remove these labels and high individual weights using (2), allowing $\epsilon m/2$ for each. Many batches actually exist even then. Colour the remaining label graph greedily with at most $L+1$ colours and split each class into batches of size $s$ and a leftover. Leftovers total at most $(L+1)s=o(m)$.

## 4. A lower bound against every preselected family

The logarithmic price cannot be reduced to a constant by merely choosing the best of many preselected sets and trimming it optimally. Write $g=\log C/\log\log C$. We first give a version of [the link splitting estimate](LinkSplitting.md) for smaller deficits using only the internal mixed-conflict theorem.

**Blocker lemma.** At a sufficiently large least failure with $n>M(C)$, for every original safe $T$ of deficit at most $C/\log C$, all but $\eta' n$ outsiders have at least $k=\lfloor c g\rfloor$ disjoint original blockers on $T$. Here $\eta'>0$ is fixed and $c>0$ is a sufficiently small absolute constant.

Suppose $N\ge\eta'n$ outsiders fail. Give each a deletion request consisting of the union of a maximal disjoint blocker list. It has at most $2k$ points and removing it allows that outsider to return. Use the hard-user step of [LinkSplitting, Section 1](LinkSplitting.md#1-a-finite-sampling-rule) with graph induced by the $N$ outsiders, all incidences hard, parameters $r'=\log C$, $s'=\lceil\log^2 C\rceil$ and $B=C$. For clarity we detail the needed estimates. Start with weights one. At each $t\in T$ its users are those requesting it. Write $Z$ for their current weight. Delete $t$ with probability
$$
             p=\max\{1/r',\min\{1,Z/(C\sqrt{s'})\}\}.
$$
At $p=1$ leave weights unchanged. Otherwise partition the users by successively removing neighbourhoods of weight above $Z/s'$ within the remaining users. Each is independent since the users lie in $N_G(t)$. There are at most $s'$ such classes. If $t$ is retained zero all user weights. On deletion keep the remainder with probability $1/2$ or any particular class with probability $1/(2s')$, taking nobody with unused probability. Divide kept weights by their overall inclusion probabilities, zero other users, and leave nonusers unchanged.

Each weight preserves conditional mean, stays at most $(2r's')^{2k}\le C^{1/4}$ for small $c$, and positivity certifies all requested deletions. The expected ordered edge weight increases by at most $2CZ/\sqrt{s'}$ conditionally. Only edges within the remainder contribute between users, with old ordered weight at most $Z^2/s'$ and inflation $2/p$ when $p<1$. Edges with just one user preserve mean. Since the expected sum of user weights over the steps is at most $2kN$, final expected ordered edge weight is $O(CN)$ and expected deletions are at most
$$
             C/r'+2kN/(C\sqrt{s'})=O(C/\log C).
$$
Here $n=O(C^2/\log C)$ follows by deleting a closed neighbourhood and using comparison at $C-1$.

Sample independently conditional on the final weights with probabilities $\theta w_x$, $\theta=C^{-1/4}$. Write $V$ for sampled order, $E$ for induced edge count and $A$ for $T$'s initial deficit plus the number deleted. We have $\mathbb E V=\theta N$, $\mathbb E E=O(\theta^2 CN)$ and $\mathbb E A=O(C/\log C)$. The sampled independence number is at most $A$ because an independent subset can return simultaneously.

On $V\ge C^{3/2}$ take cap $a=\max\{A,\lceil C^{1/2}\rceil\}\le C$. Apply [MixedConflicts, (1)](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) to this induced graph with all edges listed as pairs. Its general pair-list version applies by the independence bound, and gives $E=\Omega(g V^2/a)$ as $V\ge a^{3/2}$. Cauchy–Schwarz therefore yields
$$
 \mathbb E E\ \ge\ \Omega\left(g\frac{(\theta N-C^{3/2})^2}{\mathbb E a}\right).
$$
Since $N=\Omega_{\eta'}(C^2/\log C)$, this exceeds the upper bound by a growing factor. This proves the lemma.

**Adversarial batches.** We may fix the same $I$ in Section 3 so that for every such $T$ at most $m/100$ labels fail the blocker conclusion, counting members of $T$ as failures. Indeed take $\eta'$ sufficiently small compared with the candidate density. The probability that a uniform sample has at least $m/100$ failures for fixed $T$ is exponentially small in $m$ by a union bound over subsets of sample positions. There are at most $(C+1)n^C=\exp(o(m))$ choices of $T$. This is compatible with the sampled degree bound.

Now prescribe **any** family of at most $\exp(c' s)$ such sets $T$, with $c'>0$ small. Even after excluding $m/4$ labels we can form $\lfloor m/(4s)\rfloor$ disjoint independent batches of size $s$ such that for every batch $P$ and every prescribed $T$,
$$
  (T-D)\cup P\text{ originally safe}
   \quad\Longrightarrow\quad |D\cap T|\ge ks/2.                    \tag{6}
$$
To see this, draw each successive batch uniformly one label at a time, excluding used labels and neighbours of the current batch. At least $m/3$ choices remain since $sL=o(m)$. For each $T$ separately, keep $k$ disjoint blockers for each successful draw from its fixed list, declaring a failure if the list is unavailable or touches a previously kept blocker in the current batch. The conditional failure probability is at most
$$
            (m/100+2ksL)/(m/3)<1/16
$$
eventually. Indeed a used point of $T$ sees at most $L$ labels. The probability of at least half failures is at most $2^s(1/16)^{s/2}$ by conditioning on specified positions. Union bound over all batches and prescribed sets proves (6), as every kept blocker needs a hit.

Thus on these batches every trimming has deficit at least $(k/2-1)s$. This holds even for a bank chosen after $I$ and for all safe subgraphs' selections that remain safe in $G$ and have the indicated size. It does not preclude choosing a fresh near-maximum after seeing $P$ or adding further entrants. For the bank in Section 3, $d=o(C/\log C)$, so both bounds apply. The logarithmic upper price and the $\Omega(g)$ lower price differ by a factor of order $\log\log C$.

## 5. Scope of the copy test

In particular copying just one full batch at $h=O(\log C)$ adds $O(s\log C)=o(C)$ points. Those copies alone cannot exceed the cap. The rest of the constructed selection matters.

Copying **all** labels at this multiplier is a different test. In fact if $H[I]$ has independence number $\alpha$, the general pair-list bound on all its edges gives $\alpha=\Omega(mg/L)=\Omega(C/\log\log C)$, since $\alpha\le C$, $m\ge C^{1+\rho}$ and greedy colouring gives $\alpha\ge m/(L+1)$, so $\log\alpha\sim\log C$. Hence a multiplier of order $\log C$ on all labels already fails on an independent set of labels alone. The batch result concerns which prescribed small supports admit an excess and which actual cliques can coexist. It does not establish a winning global change of multiplicities or a universal descent.

[Checks](assigned_bases.py) exercise assignments, subcollection tests, disjoint reservations and the lower-bound sampling step. The asymptotic arguments are paper proofs.
