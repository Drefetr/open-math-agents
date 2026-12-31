# A common price for simultaneous exchanges

The separator test in [DepthSplitting](DepthSplitting.md) distinguished points in one witness at a time. A common sample can force **one price on the union of many lists**. There is a scale at which all cheaper obstructions have a common deletion, while the next family survives every further deletion of a specified size. This gives disjoint entrant sets, with repeated omissions of a base point credited across the whole family. Section 5 separates the common price from all the individual ones.

## 1. Finite alternative

Let $G$ be four-clique-free of order $n$ and safe rank at most $C$. Freeze bare edges and triangles after an initial deletion $Y$, in $H=G-Y$. Prescribe a safe seed $X$ and previously used points $D$ disjoint from it. Put
$$
 F=V(H)-(D\cup X),\qquad t(S)=C-|S\cap F|,\qquad
 a=\min_{S\supseteq X,\ S\ \mathrm{safe\ in}\ H}t(S)>0 .
$$
Choose any minimizer, retaining just $X$ and its fresh part $B$. Thus $|B|=C-a$. Take
$$
 R=F-N_H(X),\quad k=n-|R|,\quad
 I\subseteq R-B,\qquad f(q)=q+\frac{q}{2+\log(1+q/a)} .
$$
The sample $I$ is fixed. Let $b\ge1$ bound $|S\cap I|$ over all safe $S$ of $H$. The trivial choice $|I|$ works. Let $L=1+\lfloor\log_2 b\rfloor$, and choose an integer $p>0$ with
$$
                         |I|\ge k+1+2Lp .                            \tag{1}
$$
Then either there is an actual order gain at cap $C$, or there exist a power of two $r\le b$ and $Z\subseteq F-B$, $|Z|\le (L-1)p$, with the following simultaneous properties. Put $I_0=I-Z$ and $t_0(S)=C-|S\cap(F-Z)|$.

* **Common price.** For every safe $S$ through $X$ in $H$,
$$
                 t_0(S)\ge f(q)
          \qquad(0\le q<r,\ q\le |S\cap I_0|).                       \tag{2}
$$
All counts $q$ are integral. The minimum depth is still $a$ because $B$ survives.
* **Robust witnesses.** For every $Z'\subseteq F-B$ of size at most $p$ there is a safe $U=X\cup (B-J)\cup E$ with $J\subseteq B$, $E\subseteq F-(B\cup Z\cup Z')$, and a distinguished set $P\subseteq E\cap I_0$ of size $s$ satisfying
$$
                  r\le s<2r,\qquad f(s-1)\le t_0(U)<f(s).           \tag{3}
$$
Here $s$ can be chosen least among all positive counts permitting the strict upper bound while avoiding $Z\cup Z'$. Hence this individual witness also has the least-count test up to $s-1$ for selections avoiding those points.

The strong feature in (2) is that a selection can take its $q$ points from **any mixture** of witnesses, including ones obtained under different further deletions. The further deletions do not enter the common price. We do not require the restricted sets in (3) to be maximal after the forbidden entrants are restored.

## 2. Proof and Ramsey scale

For each integer $l\ge0$ let $\mathcal E_l$ consist of the sets of entrants $E=S\cap(F-B)$ of safe $S$ through $X$ with $t(S)< f(q)$ for some $1\le q\le\min(l,|S\cap I|)$. These are nonempty sets. Write $\tau_l$ for their minimum transversal size, with $\tau_0=0$.

If $\tau_b\le Lp$, take a minimum cover $A$. Clear the complement of $R$ and $A\cap R$. Copy once each of $k+|A\cap R|+1$ points in $I-A$, possible by (1). Use independent fibres and complete adjacency over edges of the induced remainder. This gives a four-clique-free graph of order $n+1$. An excess would project to an intrinsically safe set $U'$ whose size plus sampled count exceeds $C$. It is safe in $H$ by monotonicity under induced deletion and can take $X$ there. Thus $S=X\cup U'$ has $t(S)< |S\cap I|\le b$. Its entrants avoid $A$, impossible.

Otherwise telescope $\tau_l$ at endpoints $0,1,3,7,\ldots$, truncating the last endpoint to $b$. Choose the first interval $[r,\min(2r-1,b)]$ with increase greater than $p$. Take $Z$ a minimum cover at $r-1$. Removing $Z$ from any $S$ proves (2) by the lower threshold, since $t(S-Z)=t_0(S)$. At the upper threshold $Z\cup Z'$ is too small to cover. Drop $D$ from an avoiding witness and minimize the successful count. This gives (3).

For the [maximum-order](DistanceRecovery.md) first failure the order gain is impossible. Write $g=\log C/\log\log C$. Suppose $|Y|+|D|+(C+1)|X|\le Cg^A$ for fixed $A>0$. For **any fixed $M>0$** we can take $p=\lceil Cg^M\rceil$ in **any prescribed positive-density region** for the sample, with
$$
                    b=O_{A,M}(C\log g/\sqrt g)=o(C).
$$
Indeed $k\le Cg^A$ and the region remaining in $R-B$ has order $\Omega(C^2/\log C)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). Choose a sample of size $\lceil Cg^{A+M+4}\rceil$ there using [MixedConflicts, Section 4](MixedConflicts.md#4-one-sample-with-simultaneous-conditional-witnesses). Safety in $H$ implies original safety. Since $L=O(\log C)$ this meets (1). Only this scale assertion needs the sample estimate. No large lower bound on $a$ is needed.

## 3. Disjoint entrants and collective losses

Apply (3) repeatedly with $Z'$ the union of all earlier entrant sets until the total exceeds $p$. Each step adds at least $r$ and at most $C$ new points. This gives $h>p/C$ witnesses $U_i$ with disjoint $E_i$ and $P_i\subseteq E_i$, writing $s_i=|P_i|$ and $t_i=t_0(U_i)$. Their omissions $J_i$ need not be disjoint. In fact
$$
          \sum_{y\in B}m_y=\sum_i |J_i|
              =\sum_i(|E_i|+t_i-a)>p,\qquad
          m_y=|\{i:y\in J_i\}|.
$$
Thus a growing average multiplicity is forced at the Ramsey scale.

Take any $k'\ge h$. Redistribute the fresh occurrences from these witnesses and $k'-h$ copies of the base into $k'$ sets without repeats in a set, adding $X$ everywhere. Give bin $j$ exactly $q_j<r$ distinguished occurrences, with $\sum_j q_j=Q=\sum_i s_i$. Delete $z$ fresh occurrences, including $u$ distinguished ones, to make all sets safe. Then
$$
 \boxed{\quad z+\tfrac32 u+(k'-h)a
                   >\sum_j f(q_j)-\sum_i f(s_i).\quad}               \tag{4}
$$
The total final depth is $\sum_i t_i+(k'-h)a+z$. Apply (2) to the remaining distinguished counts, using $f'\le3/2$ and (3). The disjointness of the entrant sets makes the distinguished occurrences distinct. In fact the same argument works for any subfamily, with its own multiplicities.

When $r/a$ grows, choose $k'=\lceil Q/(200a)\rceil$ and loads at most $200a$. Then
$$
 z+\tfrac32u >
 Q\left(\frac1{2+\log 201}-\frac1{2+\log(1+r/a)}-\frac1{200}\right).
$$
Indeed $(k'-h)a\le Q/200$ and $s_i\ge r$. Thus every such regrouping costs $\Omega(Q)$, even if it mixes the lists arbitrarily. If $r=O(a)$, the robust witnesses are already at depth $O(a)$.

## 4. What sharing pays for

Use the original forbidden cliques of $H$ inside $X\cup B\cup\bigcup_i E_i$. Each contains an entrant. Project a conflict containing a base vertex to an entrant and a base vertex of that conflict, in any way. If it has no base vertex it must contain entrants from at least two different lists by safety of each $U_i$. Project it to two such entrants. These projections can also be chosen separately in each bin.

Assign the entrants to bins with the stated loads. Remove a set $A$ of entrants hitting all within-bin projected entrant pairs. For $y\in B$ let $d_y$ count the bins where some remaining entrant projects to $y$ in that bin. Then
$$
 \boxed{\quad |A|+\tfrac32|A\cap\bigcup_i P_i|
          +\sum_{y\in B}(d_y-m_y)_+ +(k'-h)a
             >\sum_j f(q_j)-\sum_i f(s_i).\quad}                      \tag{5}
$$
Indeed $y$ has exactly $k'-m_y$ occurrences. Arrange the $m_y$ omissions in touched bins first and delete only the excess contacts' copies of $y$. Every surviving bin now avoids all its projected pairs. Apply (4). In contrast to summing individual bounds, even an omission earned by a completely different list is available at $y$. The cost counts that point at most once per bin regardless of how many original triangles it blocks.

The test need not overcharge a particular mixing. For fixed assignment of entrants and a fixed set $A$ of entrants discarded, consider any feasible choices of retained base vertices in the bins. In each bin every conflict either loses an entrant or loses a base vertex. If it loses an entrant, choose a permitted pair involving that entrant (in the no-base case there is another list in that conflict). Otherwise project through a missing base vertex. This certifies feasibility at no greater cost. Thus minimizing the first three terms of (5) over bin-specific projections and valid $A$ gives the exact minimum of $z+3u/2$ for the assigned entrants with freely placed base occurrences. The necessary inequality itself may still be slack.

**The saving in (5) can be linear.** In one tree take a point $y$ adjacent to three entrants $u,v,w$, each of which has its own private leaf. Use $y$ and all leaves as a maximum base. One exchange takes $u,v$ and the second takes $w$, each keeping all compatible base points. Send $u,w$ to the first bin and $v$ to the second. An additional base supplies a third bin. The two individual repeated-contact charges at $y$ would sum to one. In the joint placement $m_y=d_y=2$, so $y$ fits in the third bin at no cost. All leaves also fit, since each misses only its entrant's bin. Disjoint copies scale the saving. This illustrates the accounting alone, without the threshold hypotheses.

## 5. Individual prices can miss a cheap mixed selection

Here is a family for the distinction, with $Y=D=\varnothing$. Take an isolated seed of size $a$ and two disjoint modules. In each module use two disjoint complete bipartite graphs, with shore sizes
$$
        (b,b),\qquad (s-b,s-b+t-a),
\quad b=\lfloor3a/5\rfloor,\qquad t=\lceil f(s-1)\rceil,
$$
where $a$ is large and $s\ge 4a$. The cap $C$ is the seed plus both long-shore totals, choosing one designated base shore in each tie. Let $P_i$ consist of the two opposite shores in module $i$. Switching all of that module gives a witness at depth $t<f(s)$, since $f$ increases by more than one per step.

Each $P_i$ individually satisfies the entire lower price through $s-1$. Taking at most $b$ points costs at least $a\ge f(b)$. Taking more forces use of the costly short shore and costs at least $t$. But switching just the two tied shores together gives $2b$ distinguished points at depth $a<f(2b)$, since $2b>a$ for large $a$. Hence the common lower price fails already far below $s$. This verifies why a simultaneous choice is necessary. This family is below Ramsey order and does not resist the new test.

[Finite checks](packed_prices.py) exercise the transversal jump, actual copy output, weighted mixing with shared triangle tips, and the two-module separation. The remaining obstruction is a common sample for which the robust exchange families pay (5) under every assignment. Growing average omission multiplicity alone does not control the bin counts or the entrant conflicts. This is a paper result, with no comparison theorem or new finite threshold.
