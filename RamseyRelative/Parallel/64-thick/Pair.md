# Two consecutive triangles over the same exterior

This is an order test on the original host, independent of whether a link is an odd cycle. We use the [first-failure assumptions](README.md) and no extra optimization. The cycle may have arbitrary attached trees.

## 1. A common deletion and what equality forces

Let $abc,abd$ be consecutive across the double edge $ab$, and put $D=\{a,b,c,d\}$. In particular $cd$ is absent. Look for $X\subseteq V(G)\setminus D$ with the following properties on $P=V(G)\setminus(D\cup X)$.

1. No vertex of $P$ has a bare contact into $D$ or completes a triangle with two points of $D$.
2. For each vertex of $D$, its neighbours in $P$ are independent.

One way to find the minimum is to take all the individually excluded vertices in (1), then a minimum vertex cover of the union of the four remaining links. The proof works with **any** such $X$. It is enough to have precisely the two ambient returns used below on every ambient-safe subset of $P$.

**Theorem.** We have $|X|\ge10$. If $|X|=10$, all of the following hold.

* $M(C)-M(C-3)=13$, $|P|=M(C-3)$, and any four further deletions in $P$ leave an intrinsic $(C-3)$-set.
* For every $x\in X$, every intrinsic $(C-2)$-set of $G[P+x]$ contains $x$ and is blocked by **one of $c,d$ alone** in ambient safety. Such sets exist. If $x$ has no bare contact to either tip, each such set contains an edge $xz$ with $z\in P$ and $xz$ on a triangle with $c$ or $d$. In particular every member of $X$ sees a tip.
* Suppose $x\not\sim d$, $cx$ is marked, and there is at most one $z\in P$ completing $cx$. Then there must be exactly one. The pair $xz$ is marked in $G[P+x]$, and no partial signing of this graph splitting every touched triangle can touch $xz$. There is a private witness for $cxz$ containing $d$ and one of $a,b$, missing the other and all of $X-x$.

**Proof.** Every ambient-safe subset of $P$ can take either $A=\{a,c,d\}$ or $B=\{b,c,d\}$. Thus for $p=C-3$,
$$
 M(C)+1-4-|X|\le M(p).
$$
The three-step bound gives the first inequality and equality data. At equality the four-step bound gives $M(p)-M(p-1)\ge18-13=5$. This proves the four-deletion survival by smaller-cap comparison, with fresh intrinsic markings.

For $x\in X$ the graph on $P+x$ has order $M(p)+1$, so has an intrinsic $(p+1)$-set $T$. Each such set contains $x$. Its part off $x$ is intrinsic on $P$, since a selected pair could not have relied on the selected $x$ as its witness. Now $x$ misses at least one of $a,b$, say $b$, by the exact multiplicity of $ab$. The set $T+B$ is over cap. A conflict must use $x$ since $(T-x)+B$ works. It cannot use $b$ since $xb$ is absent. It uses exactly one of $c,d$ since $T$ lifts to $G$ and the tips are nonadjacent. This proves the second assertion.

In the singleton test the only possible conflict in $T+B$ is $cxz$. This gives the private witness, and $xz$ must be marked by intrinsic safety of $T$. If a partial signing touches it, flip to give it positive sign and erase the negative edges. Every positive edge becomes bare and each destroyed triangle contains such an edge. Old bare edges persist, so **every** safe set of the edited graph was safe before and now misses at least one end of $xz$. This gives cap $p$ on $M(p)+1$ points, impossible. The case missing $a$ uses $A$. $\square$

## 2. A strict bound from a turn on the cycle

Assume in addition that $x$ is an exterior tip on $ac$ (that is, $x\notin D$ and $acx$ is a triangle), $xd$ is absent and $cx$ is double with other triangle $cxz$. Suppose the double edge $xz$ runs **from $cxz$ toward the cycle** in its odd unicyclic component, or is itself a cycle edge. Then
$$
                         |X|\ge11.
$$
In particular the test applies to the four consecutive triangle rows
$$
 abd,\quad abc,\quad acx,\quad cxz
$$
on a double-edge cycle when $xz$ is its next joining edge and $xd$ is absent. Nothing is required of the unused edges on these rows. For example in the square of a cycle of length at least seven, consecutive triples have this incidence pattern, including the missing $xd$ (the whole square graph need not satisfy the other hypotheses).

Indeed $x$ must be deleted by condition (1), and at cost ten §1 forces $z\in P$ and forbids any partial signing touching $xz$ in $G[P+x]$. But the row $cxz$ is missing there. If $xz$ is on the cycle, start with it positive and alternate the cycle columns, leaving the possible same-sign meeting at precisely that missing row. If it leads toward the cycle, alternate along the path toward it, then give the two cycle columns at the attachment the same sign opposite the last path sign. Alternate around the rest, possible by oddness. All other columns stay blank. Every touched row except the missing one is split, even with arbitrary attachments. Restrict these signs to surviving marked edges. A surviving triangle keeps all its edges marked and therefore keeps its split. The pair $xz$ stays marked by §1. This is the forbidden signing.

Equivalently, in this subcase a common deletion of cost at most ten suffices for comparison, including at an exact thirteen-point Ramsey difference. A consecutive run sharing one apex need not make the turn just specified. In particular the proof does not dispose of the wheel.

## 3. The same tops against both private witnesses

Still at cost ten, take any intrinsic $p$-set $L$ on $P$ after up to four deletions. Then $L+A,L+B$ are ambient maxima, and $L+D$ is a $(C+1)$-witness for erasing $ab$ with **both** old triangles. Indeed there are no other conflicts and the other triangle edges stay marked by thickness. In contrast, when these rows are in an odd unicyclic component take **any** of their private witnesses $T_c+abc,T_d+abd$ from [Wheel §1](Wheel.md), where the letters following the plus denote a set.

Both $T_c,T_d$ meet $X$. For instance $T_c$ omits $d$ by privacy and is ambient-safe of size $p+1$, impossible inside $P$ by return. If $T_c$ uses just one $x\in X$, the argument with the endpoint missed by $x$ forces a conflict of $T_c$ with **$d$ alone**, through $x$. The tip $c$ is available by privacy. This argument needs only ambient safety of $T_c$. The symmetric assertion holds with $c,d$ exchanged. In particular if the other tip can return individually to a private remainder, that remainder uses at least two labels of $X$.

There is a simultaneous matching restriction for **each** surviving $L$. For $u=a,b$, compare the maximum $L+\{u,c,d\}$ with both $T_c+\{u,c\}$ and $T_d+\{u,d\}$. In the first comparison match
$$
 (L\setminus T_c)+d\quad\text{to}\quad T_c\setminus L,
$$
and in the second exchange $c,d$. Use only bare edges and pairs belonging to a triangle within the corresponding union. Perfect matchings follow by the Hall swap in [Wheel §3](Wheel.md). We can require the match of $d$ in the first comparison to come from a conflict already present upon adding **just $d$** to $T_c+\{u,c\}$. To see this, keep those edges only at $d$ and run Hall in the direction inserting a subset of the left class into the second maximum. A conflict involving another inserted vertex is covered by that vertex's unrestricted conflict neighbours in the right class. If $d$ is the only inserted vertex in the conflict, the restricted rule still covers it. Every conflict must meet the right class since the first maximum is safe.

Thus if $d$ can return to $T_c$ alone, the two restricted matchings for $u=a,b$ must match $d$ to distinct points of $T_c\setminus L$ in $N(d)\cap N(u)$. They are distinct since the only common neighbours of $a,b$ are $c,d$. Both points lie in $X$ by condition (1) for $P$. All four matchings test the same $L$, with no demand that different matchings be disjoint.
