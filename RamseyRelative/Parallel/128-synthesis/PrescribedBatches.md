# Prescribed batches with disjoint full witnesses

[WitnessBundles](WitnessBundles.md) forced a common selection within each label's bundle. Here one can prescribe **which labels share their selection**. The batches can have polynomial size. We also reserve all points of the witnessing forbidden cliques, including triangle tips. The selections themselves may overlap outside the reserved points.

The change is to use the smaller-cap order directly and allow each label to draw from a large neighbourhood as the construction proceeds. We do not need maximum order at the failing cap. The resulting near-maxima need not pass the copy activity test in WitnessBundles. Section 5 recovers activity for adaptively chosen batches.

## 1. Finite statement

Use a four-clique-free $G$ of safe cap $C$, order $n>M(C)$, at the least failing cap. Here $M(j)$ is the largest triangle-free order of independence number at most $j$, with $M(0)=0$. Original conflicts are bare edges and triangles. A blocker of $i$ is the rest of such a conflict containing $i$. Degrees are at most $C$ since every neighbourhood is safe.

Take $m$ labels $I$. Give each $i\in I$ a list of $r$ disjoint blockers outside $I$. Lists of different labels may overlap. Let $L$ bound the number of lists using any point. Partition the labels into $q$ nonempty originally safe batches of size at most $s$. Fix $b\ge1$, put $H_q=\sum_{j=1}^q1/j$, and choose $s\le d<C$ with
$$
 \begin{aligned}
 m+sC+5bm &< n-M(C-d-1),\\
 r &\ge d+5bs(1+L H_q).                                      \tag{1}
 \end{aligned}
$$

**Theorem.** In some order of the batches $P$ we can choose a set $U_P$ of size $C-d$ outside $I$, anticomplete to $P$. The selection $S_P=P\cup U_P$ is originally safe and has trace exactly $P$ on $I$. For each $i\in P$ there are $b$ routes $i,x,y$ with the following full witnesses.

* $x$ belongs to a listed blocker of $i$. That whole blocker is outside $S_P$.
* $y\in U_P$ and $x,y$ lie in a common original forbidden clique $F$. All its points outside $U_P$ are members of listed blockers of $i$.
* Reserve $F$ together with a whole listed blocker for **each** of its points outside $U_P$. These sets of at most five points are disjoint across every route, label and batch. They avoid $I$. Every later $U$ avoids all earlier reservations.

The label itself can repeat within its bundle. Both edges of each path are actual edges of $G$. A bare witness has its original bareness. A triangular witness includes all three vertices. Any subset of $P$ can replace $P$ with the very same $U_P$, retaining the routes of its chosen labels. There is no requirement that $U_P$ avoid future reservations.

If the first inequality holds and a required $U_P$ cannot be found in the proof below, the remaining induced graph is a smaller-cap counterexample. The scheduling and local disjointness steps are purely finite.

## 2. Local packing

For the current batch delete $I$, its batch neighbours $N_G(P)$ and all earlier reservations. The bill is at most $m+sC+5bm$. By (1) the induced remainder has order above $M(C-d-1)$ and hence has an intrinsically safe $U=U_P$ of size $C-d$. Original safety follows because induction of a subgraph can only add bare constraints on surviving edges. Anticompleteness gives the assertion for $P\cup U$.

Process the labels of $P$ in any order. At label $i$ discard its blockers touching previous reservations and pick one point from each remaining blocker to form $X$. Put $U'=U$ minus reservations in the current batch. The whole list lies in $N(i)$, disjoint from $U$, and $X$ is originally safe. Every conflict in $X\cup U'$ is mixed. Every transversal costs at least $|X|+|U'|-C$, since its complement is originally safe.

Whenever this lower bound is at least $5b$, select a mixed conflict $F$. For each point in $F\cap X$ reserve its entire corresponding blocker as well as $F$. This uses at most five points, since at most two of the three points can be in $X$. Remove the reserved points from $X\cup U'$ **without recomputing conflicts**. After fewer than $b$ choices fewer than $5b$ points have been removed, so some mixed conflict remains. All later choices at this label have disjoint reservations since the original blockers are disjoint and miss $U$. In each conflict choose any $x\in F\cap X$ and $y\in F\cap U'$. The argument allows these choices to be adversarial.

More exactly, if $z$ points have been reserved **inside this batch** before starting $i$, and the number of its blockers lost before the batch is $w_i$, then
$$
                |X|+|U_{\rm unused}|-C\ge r-w_i-z-d.            \tag{2}
$$
Each of the $z$ points can damage at most one blocker or remove one point of $U$, never both. Earlier batches miss $U$. Thus the local proof uses the sufficient condition $r-w_i\ge d+5bs$ at the start of the batch, since $z\le5b(s-1)$. This accounting avoids charging reserved points twice.

## 3. Serving the most depleted batch first

Give each pending batch the score $\max_{i\in P}w_i$. Always process a highest score. Each step adds a total of at most $D=5bsL$ to the scores of all remaining batches. Indeed each reserved point occurs in at most $L$ lists and damages at most one blocker in each.

Before any step the mean of the $j$ largest remaining scores is at most $D\sum_{k=j}^{q-1}1/k$ for every available $j$. Initially this holds. Immediately after removing a largest score the top $j$ average is at most the previous top $j+1$ average. Increments then raise it by at most $D/j$. This proves the bound by induction. In particular every batch starts with $w_i\le D H_q$ and (1) supplies (2) with the required margin. This completes the proof.

## 4. Polynomial scales in the original graph

Fix $\rho,\sigma,\beta>0$ with
$$
                         \rho+\sigma+\beta<1 .
$$
In **any fixed positive-density region** at a sufficiently large least failure there are $m=\lceil C^{1+\rho}\rceil$ labels for which the theorem works for every partition into safe batches of size at most $s=\lfloor C^\sigma\rfloor$, with $b=\lfloor C^\beta\rfloor$. The deficit of each selection is at most
$$
        d=O\left(C^{(1+\max\{\rho+\beta,\sigma\})/2}\sqrt{\log C}\right)=o(C).
$$
In particular $mb=\Theta(C^{1+\rho+\beta})$ routes coexist with whole disjoint witnesses. Taking $\sigma$ small allows any fixed exponent strictly between one and two for the total. The partition can be chosen after fixing the labels and lists. The output is constructed afresh for the requested partition.

Here are the inputs. By [MixedConflicts, (1)](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) as in [MovingBases](MovingBases.md#2-finding-the-pools-at-ramsey-order), the region contains $\Omega(n)$ candidates each with $\Omega(ng/C)$ disjoint original blockers, $g=\log C/\log\log C$. Indeed at each vertex take a maximal disjoint family of blockers in the remaining region and charge the spokes to their points. These edges include every bare edge and hit every triangle, so their total is $\Omega(n^2g/C)$ while the region has at least half its initial size. Peel a vertex with the claimed list each time. By [classical Ramsey growth as used in RankLoss](RankLoss.md#1-the-price-through-a-vertex), $ng/C=\Omega(C/\log\log C)$.

Take a uniform $m$-sample of the candidates. Each vertex has at most $C$ neighbours, so the expected sampled degree is $O(C^\rho\log C)$. Counting subsets gives probability at most $(e\,O(C^\rho\log C)/l)^l$ for at least $l$ sampled neighbours. A union bound gives a sample with all sampled degrees at most $L=O(C^\rho\log C)$, since $n\le C(C+1)$ by greedy colouring. Delete blockers meeting the sample from each chosen list, losing at most $L$. Each point occurs in at most $L$ remaining lists, and $r=\Omega(C/\log\log C)$ still works. This argument needs no four-clique-free independence preprint.

The second cost in (1) beyond $d$ is $O(C^{\rho+\sigma+\beta}\log^2 C)=o(r)$. For the first cost use $n-M(C-d-1)>M(d+1)$ by disjoint union and take the constant in the displayed deficit sufficiently large. Finally, large batches really exist. Greedily colour $G[I]$ with at most $L+1$ colours and split each independent class into groups of size $s$ and a leftover. At most $(L+1)s=o(m)$ labels are in leftovers.

## 5. Keeping activity when the batches can be chosen adaptively

There is a complementary statement at **maximum order** $n=L(C)>M(C)$. Fix any constant $A_0>0$. We can choose $m=\lceil Cg^{A_0}\rceil$ labels in the region and disjointly batch all but $o(m)$ of them. For **any** original safe seed $P$ of size $p=\lfloor g^{A_0}\rfloor$, the batching can be done with the same sample and lists, chosen before $P$. Each batch $B$ is exactly the sample trace of an intrinsic selection $S$ in its current remainder, and $P\cup S$ is originally safe. With $h=\lfloor g^{1/4}\rfloor$, $b=\lfloor g^{1/8}\rfloor$ we have
$$
 p\le C-|S|<h|B|,\qquad C-|S|=O(C\log g/g^{1/4}) .
$$
Thus the **whole batch** is active. Every label in it gets $b$ routes with globally disjoint full witnesses, reserving at most six points per route. The internal point $x$ is omitted from $S$, the terminal $y$ belongs to $S-I$, and every reserved point avoids $I\cup P$. Here the other point of a two-point blocker may belong to $S$. The batch size exceeds $p/h$, which can exceed any prescribed fixed power of $g$ by the choice of $A_0$.

Use the candidate sampling of Section 4 with $L=O(g^{A_0}\log C)$ and additionally impose [MixedConflicts, (3)](MixedConflicts.md#4-one-sample-with-simultaneous-conditional-witnesses). Both hold with probability tending to one. Thus every original safe set meets $I$ in at most $a=O(C\log g/\sqrt g)$. The common list size remains $r=\Omega(C/\log\log C)$. Remove blockers meeting $P$ from consideration, losing at most $p$ per list.

Initially delete $N[P]$. At every step keep deleted all earlier batched labels and reservations. Also delete any remaining label that has lost at least $r/4$ blockers to earlier reservations. These last deletions affect no lists, since all blockers avoid $I$. There are at most $24bmL/r=o(m)$ such labels in total, by the incidence bound. The initial neighbourhood contains at most $(1+L)p=o(m)$ labels. With $K$ the current deletion cost we always have
$$
 K\le (C+1)p + m + 6bm = O(bm).
$$
Only $P$ itself and the previous reservations must be avoided by the blocker lists. Deleted neighbours of the seed are allowed as original internal points.

If $u$ labels remain and $hu>K$, give every surviving label $h$ extra independent twins over the induced remainder. This would gain order, so a safe set of size above $C$ projects to an intrinsic $S$ with $C-|S|<h|S\cap I|$. Indeed fibres over an original bare pair of the remainder cannot gain a tip, and triangles lift. The seed returns by anticompleteness, giving the lower bound $p$. Use $B=S\cap I$ as the next batch. At termination $u\le K/h=o(m)$, proving coverage.

For each $i\in B$ discard the blockers meeting the seed or any reservation so far. At least $3r/4-p-6ba$ remain, since the current batch costs at most $6ba$. From each choose an omitted point to form $X$, possible by original safety of $S$ containing $i$. Take $U'$ to be $S-I$ minus the reservations so far. Earlier batches miss $S$, hence
$$
       |X|+|U'|-C\ge 3r/4-p-(12b+h+1)a\ge6b
$$
eventually. Modify the local packing of Section 2. A terminal could itself be a partner in another blocker on this list. For each chosen mixed conflict reserve its vertices and **every currently available blocker of this label meeting it**, including through a terminal. These blockers are disjoint and have size at most two, so this closure costs at most six points. Remove all those points before the next choice. This ensures even a blocker whose partner was used as a terminal cannot cause a later collision. All subsequent batches avoid these reservations. This proves the active version.

**A single superpolynomial choice in $g$.** One can also replace $g^{A_0}$ throughout Section 5 by $J=\exp(g^{1/8})$, with $a=O(Cg^{-3/8})$. This gives a single minimum batch size above every fixed power of $\log C$. Here is the needed adjustment to the sample proof, since a bound for fixed $A_0$ alone would not justify substitution.

In [the record argument](MixedConflicts.md#4-one-sample-with-simultaneous-conditional-witnesses) stop at fraction $\delta=J^{-2}$ of the candidate region. All phases stay above $C^{3/2}$ for sufficiently large $C$, so one fixed exponent suffices in the conflict estimate. Each halving phase records at most $O(C/\sqrt g)$ points. There are $O(\log J)$ phases, hence take an integer record bound $R=\lceil K_0 Cg^{-3/8}\rceil$. For $m=\lceil CJ\rceil$, the same replay and conditional sampling bound on reaching $R+4R$ selected points is
$$
 \left(\sum_{i=0}^R\binom mi\right)\binom m{4R}(2\delta)^{4R}
 \le (em/R)^R\left(\frac{2em\delta}{4R}\right)^{4R}=o(1).
$$
Indeed the log of the right side is $(-3+o(1))R\log J$. Sampled degree is at most $L=O(J\log C)$ as before. Now $bL/r=o(1)$, $(1+L)p=o(m)$ and $(12b+h+1)a=o(r)$, so the same construction applies, with deficit $O(Cg^{-1/8})$. This proof uses only the finite record procedure and the uniform conflict estimate.

## 6. Boundary

Section 4 forces near-maxima through preassigned batches even when the batches are much larger than the minimum number of labels previously forced by a seed. It does not force the inequality $d<h|P|$ used to gain order by copying at multiplier $h$. In fact for full batches and the displayed choice of depth with a fixed positive leading constant, $d/s$ grows as a positive power of $C$ since $(1+\max\{\rho+\beta,\sigma\})/2>\sigma$. The routes are compulsory by comparison after neighbourhood deletion. They do not yet compensate the cost of that deletion. A sharper way of retaining the batch while losing fewer ranks, or a way to exploit the many disjoint mixed cliques without paying that loss, is still needed. In Section 5 the activity is real, but a prescribed subcollection need not be active on its own. The selection can spend its entire deficit against the other labels of the same batch.

[Checks](prescribed_batches.py) exercise the scheduling inequality, whole-clique reservations and simultaneous traces.
