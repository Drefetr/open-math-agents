# When only the whole family of rows can pay

A common deletion can fund arbitrarily many [repeated rows](NeutralRows.md) even when **every proper subfamily loses order and every merger of two rows loses order** in the same conditional-price model. The full construction gains a vertex and drops the cap by the number of rows. There is a compatibility issue even for two rows with disjoint openings. Installing one can restore exactly the support the other needed to destroy.

## 1. Common payment

Use the positive twin weights of [NeutralRows](NeutralRows.md), or unit weights. In a four-clique-free graph $G$ of safe rank $C$, open pairwise anticomplete, disjoint, nonempty safe sets $J_i$. Safety excludes original bare edges and triangles. Write $D=\bigcup_i J_i$, $J_A=\bigcup_{i\in A}J_i$, and
$$
 d_A=C-\max_{S\supseteq J_A}w(S-J_A),\qquad
 \delta_A=d_A-w(J_A)
$$
over original safe sets. Choose nonnegative integer bonuses $h_i$ with
$$
                 \sum_{i\in A}h_i\le\delta_A \qquad(\text{all }A).
$$
This is a simultaneous price. Individual deficits need not add. One sufficient certificate for the quotas is to charge disjoint regions of each original selection with local upper bounds summing to $C$, dropping by $h_i$ in region $i$ whenever $J_i$ is present.

Pay $Y$ outside $D$. On $H=G-D-Y$ install $w(J_i)+h_i$ independent sites of type $i$, no edges between any sites, each with the same originally safe row $R_i\subseteq P_i=N_G(J_i)\cap V(H)$. Require that every safe selection containing a site of type $i$ can restore $J_i$ alongside its entire selected exterior in $G$.

Then order increases by $\sum h_i-w(Y)$ at cap at most $C$. Indeed no original bare edge gains support and no site sees a triangle. If the represented types are $A$, all their returns work together by anticompleteness. Exterior weight is at most $C-d_A$. At a least failure, first maximise order and then minimise twin-class count as in NeutralRows. If at least one $J_i$ has two or more quotient vertices, every working family must therefore satisfy
$$
                     w(Y)\ge 1+\sum_i h_i.                     \tag{1}
$$
A tie also reduces the number of classes. The same result holds for every regrouping, using the corresponding unions and quotas.

## 2. Exact common deletion by paths

Start with $H_0=G-D$ and boundaries there. In $J_i\cup V(H_0)$ take the exterior traces of **original** forbidden cliques meeting both parts. Denote singleton points by $F_i$ and pair traces by $E_i$. The following minimum is exact for the row requirements above, independently of the bonuses.

* Choose any subset $B$ of $\bigcup E_i$ to keep bare when both endpoints survive. For each $ab\in B$ add the physical record $\{a,b,z\}$ for every common neighbour $z$ in $H_0$.
* In each boundary nominate one omission per original forbidden clique there and per pair in $B$ contained there, even if traced by a different type.
* In network $i$ use the two signs of each boundary point, positive for required isolate and negative for omission. Use both orientations of $a^+\to b^-$ on every boundary edge and of $a^-\to b^+$ on every pair in $E_i-B$. Sources are $F_i$ positive and nominees negative. Targets are their opposites.
* For every simple source-to-target path, including length zero, record the underlying physical vertices and the full reasons for its terminals. Each nominee reason contributes its whole nominated set, a singleton reason just itself. Include all choices of reasons. No supporting tips are needed on these paths.

**The least payment is the minimum over these choices of the weighted transversal number of the union of all records.** Count a physical vertex just once across types, paths and tip records. In particular (1) bounds every such common transversal from below.

To prove sufficiency delete a transversal. Drop vanished reasons and restrict the networks to surviving points. No path remains. In each row take every point except those reached negatively. Reachability cannot give both signs by reversal and complementation of the arcs. Thus reached positives are isolated. Nominations make the rows originally safe and keep both ends of any protected pair from appearing together in any row. The tip records then ensure that surviving protected pairs are bare in the output. Every remaining pair trace has an isolated endpoint in its own row or has both endpoints in it. These conditions block every mixed conflict with a selected site, proving the requirements.

Conversely take working rows and protect precisely the surviving traced pairs bare in the final output. All their tip records are hit. Surviving singleton traces must be row isolates by testing a site with that point. Each unprotected surviving trace is supported somewhere in the output. Unless it has an isolated endpoint or both ends in its own row, the two endpoints and one site of its type are safe together, violating restoration. Hence the implications hold. Nominate actual omissions on surviving sets and arbitrarily on vanished ones. Every path record must meet the payment. This proves exactness without assuming independently feasible rows coexist.

For example join two independent points $x,y$ to all endpoints of a matching of size $t\ge2$. The cap is $\max(2t,t+2)=2t$. Open the points separately as two types, installing one site each. The empty row for $x$ and the entire matching for $y$ each pass in isolation on the same remainder. Together the latter restores all matching edges, so all $2t$ endpoints and the empty-row site are safe. Even zero bonuses can break the cap if the protection choices are made separately.

## 3. Arbitrarily many indispensable types

Fix $m\ge2$, $t\ge m+3$ and $q=m(t-2)-1$. Use unit weights. Construct $m$ anticomplete gate pairs $u_i v_i$ each with $t$ independent common tips. For each tip $s$ add four private neighbours $a,b,c,d$ of $u_i$ and the cycle
$$
                        s\,a\,b\,c\,d\,s .
$$
Give each $v_i$ one helper adjacent to it and all its tips. Add $q$ independent common supporters adjacent exactly to all private path vertices $a,b,c,d$ before the leaf step. For each pair of distinct groups add $m+2$ disjoint paths $u_i\,p\,p'\,u_j$ with fresh interiors. Finally give **each** private path vertex, helper, supporter and connecting path interior its own pendant leaf. No other edges.

The graph is connected and four-clique-free. Each gate link is triangle-free, supporters see disjoint paths, and away from gates and supporters there are no triangles. Let $L$ count leaves. Each leaf pair contributes at most one. In a gate group one can take all tips and one gate, or both gates and no tips. The first choice is safe with all leaves since every gate spoke is marked. Therefore
$$
             C=L+m(t+1),\qquad \delta_A=|A|(t-1)
$$
for every subfamily of gate pairs, by taking both gates precisely on $A$. Every vertex belongs to a maximum. To take a nonleaf auxiliary vertex replace its leaf, choosing $v_i$ for a private path vertex or a connecting interior on side $i$, and $u_i$ for a helper. Erasing any designated gate edge permits a safe $C+1$ selection by adding the second gate to the all-leaf maximum. The spokes still have their private or helper supports.

Open any $r>0$ gate pairs, partitioned arbitrarily into types, one repeated row per part. The total available bonus is at most $r(t-1)$. As long as one supporter survives, each opened tip cycle must lose a vertex. Otherwise $s$ must be isolated in its row, forcing $a,d$ out. The supported traces $ab,cd$ force $b,c$ to be isolates, impossible since adjacent. These cycles are disjoint. Hence the bill is at least $rt$ or all $q$ supporters are paid. For $r<m$,
$$
                 q-(m-1)(t-1)=t-m-2>0.
$$
For $r=m$ any merger also requires a payment on every one of the $m+2$ connecting paths between the merged groups. Both interiors would be compulsory isolates by original bare gate contacts. These payments are disjoint from the supporters, and $q+m+2>m(t-1)$. This excludes even order ties in all those cases.

Open all groups separately and pay just the supporters. Each row consists of its tips and the connecting interiors adjacent to its own gate. These rows are independent and disjoint. Every remaining mixed pair trace is bare in the remainder and stays bare. Thus the exact bill is $q$. Full bonuses gain $m+1$ vertices. In fact install only $t$ sites per type. Each tip group together with its sites contributes at most $t$ by bare contacts, and the leaf pairs and orphan leaves contribute at most $L$. This gains **one vertex at cap $C-m$**.

These controls are below Ramsey order. They separate the stated return certificates, with the original conditional quotas, and make no claim about arbitrary openings or other proofs of cap preservation. The missing existence step at a least failure is to locate a family with simultaneous quotas paying the common transversal. The example rules out bounding the number of participating types by a constant on the strength of local path feasibility and sharp gate erasures alone.

[Finite checks](row_coalitions.py) compare simultaneous restoration with the common protection test and exercise the construction. No numerical Ramsey input is used.
