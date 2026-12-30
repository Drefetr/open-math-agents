# A bare contact at the opposite crossing

An extra private label can be a bare neighbour of one root and a tip of the opposite crossing. Two fifteen-site tests force different exterior selections in this case. The second test below assumes that the two opposite edges have no shared exterior tip. Neither test gives an unconditional exclusion.

## 1. Setting

Use the minimum-marked first failure of [Surrogates](Surrogates.md), of order $n=M(C)+1$. Take six safe roots in cyclic order $x,u,y,v,w,l$, with all six cycle edges present. The ambient rows for $yv,wl$ together delete fifteen labels including the six roots. Call their common exterior $D$. On $D$ each pair returns separately to every ambient-safe selection and the only possible active crossing between them is $vw$.

Write $T_{ab}=N(a)\cap N(b)$. Suppose $p\in D\cap T_{vw}$, the edge $up$ is bare and $p$ misses $x$. Define
$$
 R=D\setminus(\{p\}\cup T_{ux}),\qquad
 J=D\cap T_{ux}\cap T_{vw},\qquad Q=(D\cap T_{ux})\setminus J,\qquad
 H_0=R\cap T_{vw}.
$$
Put $H=H_0\cup J\cup\{p\}$. Assume the pair $ux$ returns to every ambient-safe selection on $R$, and the only possible active crossings on $R$ are $uy,xl,vw$. These are the hypotheses needed below. In the mixed price case the third row deletes $u,x$, their tips, $y,l$ and the additional bare contact $p$. When four tips of $ux$ are in $D$, one has $|D|=|R|+5$.

A **supported** pair below means an edge with a common neighbour in $D$. Any edge in an intrinsically safe selection of $D$ must be supported. The neighbours of $u$ in $R$ are independent and the spokes to them are marked, by the ambient row. The same holds at $x$. No member of $H$ sees $y$ or $l$, as the first two rows already delete all their own tips. In particular no member of $J$ can create a crossing at $uy,xl$. For the diagonals, the tests below require that $xv,uw$ have no tips in $D$ when present. This follows in the reciprocal row setting since $x$ is outside the row of $yv$ and $u$ outside the row of $wl$. For example a tip of $xv$ in $D$ would form with $x$ a safe pair blocking return of $yv$.

As in [Private §2](Private.md), keep $G[D]$ and install fifteen triangle-free sites. Each exterior class sees its entire group of sites. In both constructions all new edges are bare, so there are fewer marks at order $n$. Consequently some selection of intrinsic exterior size $|E|$ and compatible independent site size $k$ must satisfy $|E|+k>C$. To exclude a pattern it suffices to find an ambient-safe set in $G$ of size $|E|+k$, possibly after discarding some of $E$. The site profiles below are verified in [bare.py](bare.py) by enumeration and by the independent-set deletion recurrence.

## 2. A compulsory selection even with shared tips

For $r=u,x$ put $c(u)=y$, $c(x)=l$ and define
$$
 Z_r=R\cap T_{r c(r)},\qquad
 D_r=(R\cap N(r))\setminus H_0.
$$
Take $A\subseteq D_u$ to contain $Z_u$ and every $z\in D_u$ forming a supported pair with any member of $J$. Take $B\subseteq D_x$ analogously. With $J$ empty one may take just $A=Z_u,B=Z_x$. Choose **any** independent $A_2\subseteq R\setminus(A\cup B\cup H_0)$.

**Necessary trace.** There is an $E_0\subseteq R\cup J$ of size $C-4$ for which $E_0\cup\{p\}$ is intrinsically safe in $D$. It avoids $A,A_2$ and meets both $B$ and $H_0\cup J$. When $J$ is empty this is a selection on the original three-row exterior meeting both $Z_x$ and $H_0$ for the minimal choices of $A,B$. The quantifier allows a different selection for each guard $A_2$.

Use the following full symmetric site masks numbered from zero and the groups $A,B,H,Q,A_2$ with respective masks $192,52,3840,28672,9$.

~~~text
10770 17697 6472 26244 16833 706 9268 6200 8214 4137 4170 16517 1668 329 2074
~~~

All classes are independent and disjoint. In particular a tip shared by $ux,vw$ is assigned only to $H$. The table gives the maximum site count after deleting every group whose exterior class is hit. The four columns distinguish hits on $A,B$.

| Other hits | Neither | Only $A$ | Only $B$ | Both |
|---|---:|---:|---:|---:|
| No $H,Q$ | 6 | 5 | 5 | 4 |
| Only $Q$ | 4 | 4 | 4 | 4 |
| Only $H$, no $A_2$ | 4 | 4 | 4 | 3 |
| Only $H$, also $A_2$ | 4 | 4 | 3 | 3 |
| Both $H,Q$ | 3 | 3 | 3 | $\le3$ |

With $H$ missed the two paid pairs return together. With $H$ hit omit one of $v,w$. This pays every case with $Q$ hit. When both $H,Q$ are missed, each missed class $A,B$ permits its corresponding extra root as well.

Suppose $H$ is hit and $Q$ missed. If $B$ is missed one may add $x$ to the three returning roots. Its contacts in $E$ have marked spokes. A one-root obstruction would need a supported edge from $J$ to $D_x$, since the contacts inside $R$ are independent, $H$ is independent and $x$ misses $p$. Such an edge is covered by $B$. The crossing $xl$ is likewise covered. The analogous argument adds $u$ when $A$ is missed and $p$ absent. This asymmetry matters because $up$ is bare.

Thus a violation requires $p\in E$, $B$ hit and $A,A_2,Q$ missed. The three returning roots give $|E|\le C-3$, and the site count at most four forces equality. If $p$ were the only hit on $H$, discard $p$. The four paid roots and $u$ return to the rest, contradicting the cap. This proves the claim with $E_0=E\setminus\{p\}$.

## 3. Two more compulsory selections when $J$ is empty

Assume $J=\varnothing$ throughout §§3–4. Choose either order $(r,s)$ of $(u,x)$ and put
$$
 A=D_r,\quad B=D_s,\quad
 Y_r=Q\cap N(c(r)),\quad Y_s=Q\cap N(c(s)).
$$
Here $A,B$ cover all respective contacts in $R$ outside $H_0$. Use the groups $A,B,H_0,Q,\{p\}$ with masks $22,193,3840,28672,28928$ on the graph

~~~text
10770 17697 2376 18052 4545 8898 17460 2104 22 4137 12362 20613 3600 1057 2122
~~~

The last group consists of the $Q$ sites and site 8 of the $H_0$ group. This is legal because $p$ misses all of $Q$ by bareness of $up$, and misses $H_0$ by clique freedom. Each group is independent and the neighbourhood of each site in the exterior is independent.

| Other hits | Neither | Only $A$ | Only $B$ | Both |
|---|---:|---:|---:|---:|
| None | 5 | 5 | 5 | 4 |
| Only $H_0$ | 5 | 4 | 4 | 3 |
| Only $Q$ | 4 | 4 | 4 | 4 |
| $H_0,Q$ without $p$ | 3 | 3 | 3 | 2 |
| $p$ without $H_0$, either status of $Q$ | 4 | 3 | 4 | 3 |
| $p,H_0$, either status of $Q$ | 3 | 3 | 3 | 2 |

**Necessary trace in each order.** An intrinsically safe $E_r\subseteq D$ of size $C-3$ contains $p$, avoids $H_0,D_r$ and meets $Y_r$. Moreover $E_r$ must meet $D_s$ or $Y_s$. If it misses $D_s$, it contains at least two points of $Q$. In particular both $Y_u,Y_x$ must be nonempty, though they can intersect. These conclusions do not assert that the two selections are distinct.

To prove this, if $p$ is absent and $Q$ hit the paid pairs suffice. When both are absent, all contacts are in $R$ and $ux$ returns together. Take the four paid roots when $H_0$ is missed or three when it is hit, omitting also the extra root corresponding to each hit on $A,B$. The remaining crossings are covered, proving the first two lines. The assumption $J=\varnothing$ is essential to this argument.

With $p$ present the three paid roots suffice unless $H_0,A$ are both missed. A violation again forces $|E_r|=C-3$. Discard $p$. All four paid roots now return, and adding either extra root would exceed the cap. For $r$ the only possible obstruction is a point of $Y_r$, since its remaining contacts are independent tips in $Q$ and their spokes are marked by $ux$. For $s$ the same argument works if $D_s$ is missed. In that event if only one point of $Q$ is present, discard it as well as $p$ and restore all six, again exceeding the cap.

## 4. Varying which contacts are guarded

Fix either order as in §3. Suppose $Y_r\cap Y_s=\varnothing$. At least one of the following must occur.

1. Some point of $Y_r$ forms a supported pair with a point of $H_0\cap N(s)$.
2. Some $z\in D_r$ sees a point of $Y_r$ and forms a supported pair with a point of $Q\setminus Y_r$.

Indeed suppose both fail. Keep $B=D_s$ and the $H_0,p$ groups from §3. Use the following two revised classes on the same sites.
$$
 Q'=Q\setminus Y_r,\qquad
 A'=Y_r\cup Z_r\cup\{z\in D_r: z\text{ forms a supported pair with a point of }Q'\}.
$$
The part of $A'$ inside $R$ is independent. All points of $Y_r$ miss $Z_r$ by clique freedom at the edge $r c(r)$. The failure of condition 2 gives independence of the entire class. The overlapping site contacts at $p$ remain legal.

For $p$ present and $H_0,A'$ missed discard $p$ and return the four paid roots and $r$. A one-root conflict at $r$ between $Q'$ and $D_r$ would use a supported pair guarded by $A'$. The crossing at $r$ is also guarded. All other lines with $p$ or $Q'$ hit are paid as before.

If neither is hit, $r$ returns whenever $A'$ is missed. When $B$ is missed, the selected contacts of $s$ lie in $H_0\cap N(s)$ and $Y_r$. There is no supported edge between those sets by failure of condition 1, and each set is independent. No point of $Y_r$ witnesses the crossing at $s$ since $Y_r\cap Y_s=\varnothing$. Hence $s$ also returns when needed. If both extra roots are to return, $A'$ is missed and no tip of $ux$ is present. This proves the site payment in every case.

Thus these hypotheses would give a same-order repair with fewer marks. The necessary alternatives leave configurations with shared tips or supported obstructions unresolved.

## 5. Forcing the witnesses on the same selection

The compulsory selection in §2 can be strengthened. For every permitted auxiliary guard $A_2$, one may demand that
$$
 \forall h\in (E_0\cup\{p\})\cap H,\quad \forall b\in E_0\cap B,\qquad
 N(h)\cap N(b)\cap D\ne\varnothing .
$$
The witnesses need not be selected. In particular **one and the same** $b$ needs a common neighbour with $p$ and with another selected tip of $vw$. The additional tip may belong to $J$.

To prove it, in $G[D]$ first join every missing $H,B$ pair with no common neighbour in $D$. No triangle uses just one added edge, by the common neighbour test. None uses two or more, by independence of the two classes. All edited edges are bare. No within-class edge has been added, so the fifteen sites still produce no triangle. An exterior selection projects to an intrinsic selection before the edit, and no marks have been created. The same proof of §2 therefore forces a violating selection. Every selected $H,B$ pair must have had a common neighbour in $D$, since otherwise it is now a bare edge. This includes pairs that were edges from the outset.

One can also thin the link of $p$ **before** that completion. In the graph induced by $N(p)\cap D$, choose any collection of nontrivial bipartite components and one shore in each. Erase the spokes from $p$ to the chosen shores. Every erased edge was marked. Every lost triangle has a retained spoke to the other shore, now bare since all its witnesses in $D$ were on the erased shore. Consequently a safe selection after erasure is intrinsically safe before erasure. The classes remain independent. The preceding argument applies with the common-neighbour condition evaluated **after erasure**, for every choice of shores. The selection may depend on those choices.

For example, put $U=N(p)\cap D\cap\bigcup_{b\in B}N(b)$. Unless some member of $U$ is isolated in the link, belongs to a nonbipartite component or two members occupy opposite shores of one bipartite component, one can erase all spokes to $U$ this way. Completion would bar every $p,B$ pair, a contradiction. This gives a test on the actual remainder distinct from choosing $A_2$. In [Twenty §5](Twenty.md) the strengthened examples have an isolated common neighbour at $p$. The auxiliary guard succeeds there even though this erasure test fails.
