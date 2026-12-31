# Choosing the expensive comparison after the labels

There is an unconditional way to obtain the paid insertion of [SharedSavings](SharedSavings.md) if we can choose the expensive side. The candidates enter a prescribed selection at logarithmic cost each. We build a disjoint comparison on which the same candidates cost polynomially many points each. The **actual first blockers and second witnesses** are disjoint across all the records and survive the insertion. Several prescribed selections can use the same starts.

This uses smaller-cap order and elementary counting. It needs neither the independence preprint, a cleared cut, switch blocks, nor the assumption that an earlier allocation stalled. There is a tradeoff. The new comparison may have a larger deficit than either prescribed selection in SharedSavings. We keep both accounts below.

## 1. Result at the least failing cap

Let $G$ be four-clique-free of safe cap $C$, with $n>M(C)$ at the least failing cap. All safety tests use original bare edges and triangles unless called intrinsic. Choose

* a fixed number $b\ge1$ of prescribed safe sets $S_j$ with deficits $d_j=C-|S_j|=o(C/\log C)$, possibly overlapping;
* an allowed region $U$ missing $k=o(C^2/\log C)$ points of $G$, and any pool $W\subseteq U$ of size at least $\eta C^2/\log C$ for fixed $\eta>0$;
* positive integers $f,t,h$ with $f(ht+\log C)=o(C/\log C)$.

There are $f$ independent candidates $X$ in $W$ outside the prescribed sets. Each $x$ has at most $A=O_{b,\eta}(\log C)$ neighbours in their union. Put
$$
                 V_j=(S_j-N(X))\cup X .
$$
These are actual safe selections of deficit at most $d_j+f(A-1)$. There are also $h$ pairwise disjoint safe comparisons $T_l\subseteq U$ disjoint from all $S_j$ and $X$, with
$$
 C-|T_l|=O_b\left(\sqrt{[k+C(1+h+ft)]\log C}\right)=o(C).           \tag{1}
$$
For **every** $Y\subseteq X$ and **each** comparison,
$$
 \boxed{\quad t|Y|\le c_{T_l}(Y)\le 2(b+1)t|Y|,\qquad
                    c_{S_j}(Y)\le A|Y| .\quad}                     \tag{2}
$$
Here $c_F(Y)$ is the minimum number of deletions from $F$ permitting $Y$ to enter. On the expensive side the prices are additive across candidates. In fact each candidate sees only its own reserved points there.

For each $x,l$ there are $t$ records. Each starts with an actual blocker for $x$ inside $T_l$, either a bare neighbour or two points forming a triangle with $x$. A distinguished start $z$ in this blocker lies, for **every** $j$, in an original forbidden clique meeting $V_j-X$ and contained in $(V_j-X)\cup T_l$. Reserve these whole cliques and a whole first blocker of $x$ for every comparison point they use. All reservations exclude $X$ and are disjoint between records, even across candidates and comparisons. Within a record the starts coincide and different prescribed sets may share witnesses.

In particular one may take $h=1$, $f=\lfloor C^\alpha\rfloor$, $t=\lfloor C^\beta\rfloor$ for any $\alpha,\beta>0$ with $\alpha+\beta<1$. For one exact prescribed maximum the actual inserting selection has deficit $O(f\log C)$, while the disjoint bill is at least $ft$. More generally,
$$
          c_{T_l}(X)-(C-|V_j|)-|X|\ \ge\ ft-d_j-fA .              \tag{3}
$$
This gives a surplus of $(1-o(1))ft$ if $d_j=o(ft)$ and $t/\log C\to\infty$. The result also permits $ft$ as large as $C/\log^2 C$ with $h=1$.

## 2. The finite selection test

Write $S_*=\bigcup_j S_j$, $D=\max_j d_j$, $r=ht$, $B=2+4b$. Take positive integers $A,L$. It suffices for the record selection that
$$
\begin{aligned}
 |W|-bC-\frac{bC^2}{A}-(C+1)f(1+Br)&>C(2L+1),\\
 L-(b+1)r &> b(D+fA+Bfr).                                         \tag{4}
\end{aligned}
$$
For the stated scales take $A=\lceil K\log C\rceil$ with $K$ sufficiently large, then $L=\lfloor c C/\log C\rfloor$ with $c$ sufficiently small. The scale assumption makes $fA+fr=o(C/\log C)$.

**Supplying the next owner.** Delete from the working pool the prescribed sets, all points having more than $A$ neighbours there, and the closed neighbourhoods of all earlier candidates and all earlier reservations. Each neighbourhood is safe so degrees are at most $C$. At most $bC^2/A$ points fail the contact test. Each record uses at most $b+1$ outside blockers of size at most two and $2b$ prescribed points, hence at most $B$ points. The first inequality of (4) leaves a working pool of size greater than $C(2L+1)$.

Some vertex $x$ there has $L$ disjoint original blockers wholly in the pool. Otherwise at every vertex the union of a maximal disjoint list covers all its blockers there and costs at most $2L$ points. Repeatedly take a surviving vertex and remove it and the surviving points of its cover. The taken vertices are safe, since the earliest point of any forbidden clique among them would have eliminated another. This would give more than $C$ points. The whole list at $x$ lies in $N(x)$, so it is safe. Keep one start from each blocker.

**One start for all prescribed sets.** Construct $r$ records before moving on. Temporarily remove from each $S_j$ all neighbours of the candidates so far, including $x$, and all reserved points. Call the result $A_j$. Its deficit is at most $D+fA+Bfr$. Let $P$ consist of the starts from the current list whose blockers have not been used. A record uses at most $b+1$ blockers, so $|P|\ge L-(b+1)r$.

For a fixed $j$, call a start isolated if it belongs to no mixed original forbidden clique on $A_j\cup P$. All isolated starts can accompany $A_j$ since both sides are safe. Their number is at most $C-|A_j|$. By (4) some common start is nonisolated for every $j$. For each $j$ choose one such clique containing that start. It uses at most one additional start. Reserve the prescribed points and the entire blockers of all starts used, then repeat. This proves the stated size and disjointness. Later candidates avoid even the neighbours of all reserved points, so no later insertion removes a prescribed witness.

**Splitting after selection.** Partition the $r$ records at each candidate into $h$ classes of size $t$ in any way. Let $P_l$ be all reserved blocker points in class $l$ and $P_*=\bigcup_l P_l$. They lie in $W-S_*$. The entire $P_*$ is safe. Each candidate's part is contained in one neighbourhood and parts from different candidates are anticomplete. Moreover no candidate sees any other candidate's blocker points, by the closed-neighbourhood exclusions in both time directions.

## 3. Completing the comparisons

For class $l$, take an intrinsic maximum $R_l$ of the induced graph on
$$
 U-\left(S_*\cup N[X]\cup P_*\cup N[P_l]\cup\bigcup_{i<l} T_i\right).
$$
Then $T_l=R_l\cup P_l$ is originally safe. Indeed intrinsic safety implies original safety, and the two parts are anticomplete. Earlier completions avoided all planted points. The asserted disjointness follows, as does $N(X)\cap T_l=P_l$. The $t$ distinguished first blockers per candidate are disjoint and must each lose a point upon insertion. Deleting all that candidate's reserved points suffices, and the sets of possible blockers use disjoint points for different candidates. This proves (2).

The total deletion bill for $R_l$ is at most
$$
 K=k+bC+(C+1)f+2(b+1)fht+2(C+1)(b+1)ft+(h-1)C .
$$
If $u=C-|R_l|>0$, smaller-cap comparison gives $n-K\le M(C-u)$. By disjoint union $M(u)<K$. The [Ramsey growth bound](RankLoss.md#1-the-price-through-a-vertex) proves (1). Only the current class pays the full neighbourhood price, even if the record partition was chosen after inspecting all witnesses.

## 4. Meaning for the cleared exterior

Take $U=O$ from [ExteriorContacts](ExteriorContacts.md) and the original maximum as the sole prescribed set. The full construction is now exterior except for the retained base witnesses. Every first blocker is wholly exterior. Every second clique consists of one start and two base points, since no other mixed conflict is possible. In particular no additional start is needed. This provides $ft$ disjoint **reverse** triangles tipped by the very points used in the first blockers. Every $V_j$ contains all owners, and every comparison contains all its assigned blockers. The construction needs no assumption on the equality of individual or joint prices between previously chosen selections.

The distinction from [LinearCore](LinearCore.md#3-exact-maxima-and-a-common-safe-comparison) is the freedom to move the owners into a cheap modification of a prescribed selection. They need not belong to its original maximum. In exchange they can be drawn from any dense pool, and the total reservation can approach the linear scale up to logarithms.

The surplus in (3) is measured against the deficit of the selection **containing** the candidates. The guarantee in (1) can exceed the entire payment $ft$. Thus the theorem does not beat both deficits, force a large bill on a fixed expensive comparison, or turn the surplus into an order gain. These are paper results. [Checks](adaptive_comparisons.py) exercise the common starts, splitting, completion and omission prices.
