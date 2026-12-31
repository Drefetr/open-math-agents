# Almost complete exterior packings over a prescribed maximum

The labels can be a whole maximum safe set, with arbitrary internal edges and arbitrary shared neighbours. Instead of using all short paths as in [SparseRequests](SparseRequests.md), require **both end contacts to come from actual blockers** and the middle edge from an exterior forbidden clique. Each packed clique uses a different unordered label pair. Every maximal packing covers almost the whole exterior. We give two repetition bounds, including one with no reuse of any certificate edge outside the base.

## 1. Setting and result

Let $G$ be a four-clique-free graph of order $n>M(C)$ at the least failing cap $C$, where $M(C)$ is triangle-free Ramsey order. Maximum order works. Freeze all conflicts in $G$. A safe set contains no bare edge and no triangle. Fix **any** safe $S$ of size at least $C-C/\log C$. Write
$$
       l=\log C,\qquad h=\log l,\qquad g=l/h,\qquad X=V(G)-S.
$$
Neighbourhoods are safe, so degrees are at most $C$. Also $n=\Theta(C^2/l)$ by [Ramsey growth](RankLoss.md) and smaller-cap comparison after deleting a closed neighbourhood. All results below are for sufficiently large $C$.

For $x\in X$ a blocker is a singleton bare neighbour in $S$ or both ends of an edge in $S$ completing a triangle with $x$. At all but $O(n/g)$ outsiders take any $d=\lfloor c g\rfloor$ disjoint blockers, for a sufficiently small absolute $c>0$. Section 2 justifies availability. Project each onto **any one** of its points to form $D_x$. At exceptions take $D_x=\varnothing$. All choices can be adversarial.

A record uses an original bare edge or triangle entirely in $X$. Assign to each vertex $x$ of the clique a label in $D_x$. There must be two distinct labels, since a single neighbourhood is safe. For each clique and assignment decide in advance which two differently labelled vertices to use. If these are $x,y$ with labels $i,j$, the record gives the three-edge path $i,x,y,j$. Charge the whole exterior clique, including any third vertex.

Pack records subject to the following rules.

* An unordered label pair may be used only once. Each exterior vertex can occur in at most $b$ cliques, counting third vertices as well.
* No middle edge of a path may repeat. At each of its two interior vertices spend the assigned blocker and never spend it again there. Thus all the paths are edge-disjoint. The third vertex merely supplies a witness in this version.

**Theorem.** For $1\le b\le d/2$, every inclusion-maximal packing leaves at most
$$
              O\!\left(n h\sqrt{b/l}\right)                         \tag{1}
$$
outsiders below capacity. In particular $b=1$ gives disjoint exterior cliques covering $n-o(n)$ vertices. For $b=o(l/h^2)$ almost every outsider is used the full $b$ times. Taking $b=\lfloor c_1 l/h^2\rfloor$ with sufficiently small fixed $c_1>0$ forces $\Omega(C^2/h^2)$ distinct pairs and edge-disjoint paths.

**Stronger disjointness.** Require all edges of the packed exterior cliques to be distinct. Spend the blocker at every assigned vertex including a third vertex. The bound on unsaturated outsiders then becomes
$$
                    O\!\left(n h b/\sqrt l\right).                  \tag{2}
$$
Thus one can require disjoint exterior edges and disjoint exterior-to-label contacts of the whole certificates for a growing number of rounds. The same internal edge of $S$ may support several different outsiders.

## 2. How many outsiders have the lists?

Here is the quantitative form of the [AssignedBases blocker lemma](AssignedBases.md#4-a-lower-bound-against-every-preselected-family), using the internal [mixed-conflict estimate](MixedConflicts.md). It does not need the stronger external independence estimate in LinkSplitting.

Let $N$ outsiders fail the requirement. For each take the union of a maximal disjoint blocker list. This gives fewer than $2d$ requested deletions permitting insertion. Use the sampling argument of AssignedBases with $r'=l$, $s'=\lceil l^2\rceil$. We spell out the estimates with variable $N$.

Give each candidate weight one. At a base point let $Z$ be the current total weight of those requesting it. Delete the point with probability
$$
          p=\max(1/l,\min(1,Z/(C\sqrt{s'}))).
$$
At $p=1$ keep all weights. Otherwise successively remove neighbourhoods of weight above $Z/s'$ in the remaining user graph as independent classes. This works because the user graph is triangle-free. There are at most $s'$ such classes. On deletion keep the remainder with probability $1/2$ or one particular class with probability $1/(2s')$ each, keeping nobody with unused probability. Without deletion keep no users. Set unkept user weights to zero and divide kept ones by their inclusion probabilities. Nonusers are unchanged.

Each weight preserves conditional mean and is bounded by $(2ls')^{2d}\le C^{1/4}$ for small $c$. Only edges inside the remainder can inflate the conditional sum of ordered edge products, by at most $2Z^2/(ps')\le 2CZ/\sqrt{s'}$ in total when $p<1$. Since the expected sum of $Z$ over the base is at most $2dN$, the final expected ordered edge weight is $O(CN)$. Expected deletions are at most $C/l+2dN/(C\sqrt{s'})=O(C/l)$.

Sample candidates independently given the weights with probabilities $\theta w_x$, $\theta=C^{-1/4}$. The sampled order $V$ has expectation $\theta N$ and expected edge count is $O(\theta^2 CN)$. Every independent subset fits with the undeleted base because its requests were paid. Its order is at most the base deficit plus the deletion count. Raise this upper bound to at least $\lceil\sqrt C\rceil$, obtaining $a\le C$ with $\mathbb E a=O(C/l)$. On $V\ge C^{3/2}$ the pair-list case of MixedConflicts gives $\Omega(g V^2/a)$ edges, since $V\ge a^{3/2}$ and $\log a/\log\log a=\Theta(g)$. Cauchy–Schwarz gives
$$
        O(\theta^2 CN)\ge
            \Omega\left(g\,(\theta N-C^{3/2})_+^2/\mathbb E a\right).
$$
Hence $N=O(C^{7/4}+C^2/(gl))=O(n/g)$.

## 3. A finite inequality with overlapping lists

Use any set $Y$ of available outsiders with current lists $D'_x\subseteq D_x$. Write
$$
      W=\sum_{x\in Y}|D'_x|,\quad
      L=\max_{i\in S}|\{x\in Y:i\in D'_x\}|,\quad
      B=\sum_{x\in Y}\binom{|D'_x|}{2}.
$$
In particular $L\le C$. Give a forbidden graph $F$ on labels with $f$ edges. Give a set $E$ of $e$ forbidden exterior edges. Suppose no record on $Y$ using current lists has its designated pair outside $F$ and its designated middle edge outside $E$. Then for all $0\le p\le1$,
$$
               \boxed{C\ge pW-p^2(B+2Lf+ed^2).}                    \tag{3}
$$

Select labels independently with probability $p$. The expected number of outsiders hit at least once is at least $pW-p^2 B$ by the two-term union bound. Discard both labels on every fully selected edge of $F$. This removes at most $2Lf p^2$ hits in expectation. Assign each remaining hit outsider any surviving label from its list.

For each edge of $E$ whose endpoints were hit with **different assigned labels**, drop one endpoint. Its probability of requiring action is at most $d^2p^2$, by the distinct original trials. The surviving set is safe. Indeed any forbidden clique there has an assigned pair outside $F$ and its designated middle edge cannot belong to $E$. It would therefore be an available record. The third point of a triangle need not have a different label from both ends. Taking expectations proves (3).

## 4. Repetition

For a maximal packing of size $m$, let $Y$ consist of unsaturated nonexceptional vertices. Remove spent blockers there. We have $W\ge(d-b)|Y|$, $B\le n d^2/2$ and $m\le nb/2$. Use the spent pairs and middle edges in (3), so $f,e\le m$. If $W>2C$ take $p=2C/W$ to obtain
$$
                  W^2\le4C(B+2Lf+ed^2)=O(C^2nb).
$$
The same order bound holds for smaller $W$. Dividing by $d-b$ and adding the exceptions proves (1). Once at least half the outsiders are saturated, $3m\ge b|Y_{\rm sat}|$ gives the stated lower bound. Only maximality was used.

For the stronger rule, take $E$ to contain all used exterior edges. Now $e\le3m$ and the maximum degree on $Y$ is at most $2b$. Put $a=2b+1$. For each label properly colour its users in $Y$ along $E$ with at most $a$ colours. When selected keep only one uniformly random colour, independently at each label. An incidence survives the first draw with probability $p/a$. No used edge can have both ends assigned the same label. Delete labels on selected edges of $F$ as before. The expected loss per such edge is at most $2L/a$ conditional on both selections. Finally pay for all used edges with distinct assigned labels, costing at most $ed^2(p/a)^2$ in expectation. The same safe-set argument now excludes any clique containing even one used edge. Thus
$$
                   C\ge zW-z^2(B+2aLf+ed^2),\qquad 0\le z\le1/a .
$$
Taking $z=2C/W$ when possible yields $W=O(Cb\sqrt n)$, also valid when $W<2aC$. This proves (2).

### Changing the maximum between rounds

There is also a sequential version. In each of $b$ rounds prescribe a fresh eligible base (repetitions allowed), lists and designations, even after seeing all previous outcomes. Exclude earlier base vertices from the current exterior. Pack vertex-disjoint exterior cliques within this round, still enforcing the pair and edge rules across all rounds. Then **each** maximal round misses at most the right side of (1), or (2) under the stronger rules, of its own outsiders.

Indeed excluding all earlier bases costs at most $bC$ points, within both bounds. An available outsider has occurred only as an exterior point in earlier rounds. It has at most $3(b-1)$ incident spent edges, counting every exterior clique edge under the stronger rule and the required contacts to earlier bases. Forbid these edges even if they change roles. Discard any current blocker using such a contact to the current base. The loss is at most $3(b-1)$ by disjointness. Take $b\le d/6$ here, so at least $d/2$ choices remain at every nonexceptional available outsider. The forbidden pair list has size at most $nb/2$. On the current available exterior the forbidden edge graph has maximum degree at most $2b$, since no earlier base point remains there. Include the current round's used pairs and exclude its covered outsiders. The preceding proofs apply verbatim with these bounds. A spent label pair may become a middle edge later, since pair names alone are not spent graph edges. The stronger rule still permits reuse of edges internal to the bases.

## 5. Where reuse can still concentrate

A triangle blocker spends an edge of $S$. Different outsiders can use the same such edge. If one insists on global nonrepetition there too, remove from every current list every blocker spending an already used edge of $S$. Two different members of a new clique cannot spend the same internal edge, since that would form a four-clique. The proof of (2) still bounds the **remaining mass** $W$. In particular if $Y$ is the set of unsaturated nonexceptional outsiders, then
$$
        (d-b)|Y|\le O(Cb\sqrt n)+\sum_{e\text{ spent in }S} \mu(e),
$$
where $\mu(e)$ counts outsiders whose original chosen list used that edge. At most $3m$ different internal edges are charged. This identifies a separate concentration obstruction. For example if $G[S]$ is a matching, it has only $O(C)$ edges available in total. This observation makes no assertion that such a maximum occurs in a first failure.

This strengthens the path conclusion for large safe bases by working in the exterior with actual assigned blockers, even when the base is not independent. The packing alone does not yet give cap descent. A triangle-free Ramsey extremizer also admits the bare version, and a conversion would need to use the marked structure. [Finite checks](exterior_packing.py) test the projections and counting rules. This is a paper proof.
