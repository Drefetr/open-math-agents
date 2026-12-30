# 120 supplement · Both nine-row remainders signable

This is a paper proof under the [README §§1–2](README.md) hypotheses with **both** nines signable. It strengthens the two separate path tests there. No identification of their signings is assumed.

**Results.** On each actual side we can require minority witnesses and live even steps on the **same path**. Comparing two sides, take a maximal triangle-free part of their union containing the first side. Both arms have paths in this one graph. Failure to transport an odd witness or an even selection has a local certificate involving a triangle of the union. For a closest pair of signings, the disputed edges in these certificates lie on directed walks from one six-vertex wing to the other. A triangle-free union gives shared odd witnesses and jointly live even steps outright. Section 5 allows some triangles in that conclusion.

## 1. Labels and sides

Write $s=C-3$, $q=s+1$. The common exterior $D$ has order $M(s)-1$. Denote the two wings by
$$
 W_u=\{u,y\}\cup P_j,\qquad W_x=\{x,l\}\cup P_k .
$$
Thus $D+W_u$ is the remainder **deleting** $X_k$, and $D+W_x$ deletes $X_j$. Each has order $M(q)$ and ambient rank at most $q$. Use the row and crossing conclusions in [README §§1–3](README.md), including the fact proved there from rank-$q$ criticality that every ambient mark surviving as an edge in either remainder stays marked. Thus both signings assign signs on exactly the same ambient marked edges inside $D$, even if their only tips lie outside $D$. A bare edge of the host belongs to both sides of both signings.

Choose a signing on each remainder and a positive side in each. In either order write $K_1,K_2$ for the two full positive sides, $F_1,F_2$ for their restrictions to $D$, and $W_1,W_2$ for the corresponding wings. The notation $F_i$ also denotes its edge set. A **side on $D$** below means any spanning triangle-free subgraph $F$ of $G[D]$ containing all host bare edges there and meeting every triangle there. Each independent set of $F$ is ambient-safe. Attach $h$ on $H=D\cap T_{vw}$. The three paid roots $y,l,v$ return always, with $w$ too if $h$ is used. Thus $F+h$ has independence number $s$ by its order $M(s)$ and strict growth. A top is an independent $s$-set of this graph. A joint top is the very same set of labels independent in both $F_i+h$.

For either arm $(r,c)=(u,y),(x,l)$ take $O=R\cap N(r)$, $T=D\cap T_{ux}$, $Z=O\cap N(c)$, $B_T=T\cap N(c)$. The root contacts $V_r=D\cap N(r)$ consist of $O,T$ and also $p$ at $u$. The link $L=G[V_r]$ runs between $O$ and $T$. The bare contact $p$ is isolated there. The forced set $P$ consists of $Z,B_T$ and the bare contact if present. It is independent. In addition to the paid roots one can return $r$ if the exterior selection misses $P$ and contains no pair of $L$.

## 2. One path carrying both tests

Call an edge of a triangle in $D$ a minority for $F$ if the two other edges have the opposite membership in $F$. For an independent set $X$ of $F$ outside $V_r$ with no $F$-edge to $V_r$, allow only tops avoiding $X$. The empty set always works. Write $S$ for a top with $h$ removed if present. Call the top clean for this arm if it avoids $P$ and **every** link edge in $S$ is a minority outside $F$ in a triangle of $D$.

**Path lemma.** For every side $F$ and every such $X$, direct link edges as follows.

* From $O$ to $T$ use minorities in $F$.
* From $T$ to $O$ use minorities outside $F$ contained in a clean top avoiding $X$.

Then $Z$ reaches $B_T$. In particular both tests hold together for either sign of either actual remainder, on both arms. The even steps can use different tops. Each simple shortest path has length 3, 5 or 7 as in README §3.

**Proof.** If reachability fails let $Y$ be reachable from $Z$. Take
$$
 U=(O\cap Y)\cup(T\setminus Y)\cup P .
$$
Here $P$ adds only the possible isolated bare contact to the first two sets. No internal link edge of $U$ is a minority in $F$. No backward arc has both ends outside $U$.

Freeze $F$ off $L$. Remove every internal edge of $U$ from $F$. Outside $U$ insert every missing link edge with both ends outside $U$ that is not a minority outside $F$. The new $F'$ is still a side. Indeed each triangle has at most one link edge by clique freedom at $r$, and the changed edges are free to flip since the other two edges of each affected triangle have opposite memberships. No link edge is ambient bare.

Now $U\cup X$ is independent in $F'$. Add a site on it, nonadjacent to $h$. Order $M(s)+1$ forces an independent set of size $s+1$, necessarily using the new site since $F'+h$ has cap $s$. The other $s$ points give a top **of the original $F+h$** since all removals were internal to $U$ and the top avoids $U$. Every link edge in its projection $S$ must be an outside minority by the insertions. Hence the top is clean and avoids $X$. Each such link edge would now be a backward arc missing $U$, impossible. With none, restoration of $r$ in addition to the paid roots contradicts the cap. This proves the lemma.

In particular for an actual side, consecutive witnessing triangles need different tips just as in README §3. There is also an endpoint restriction on the arm owned by that side. Along a path of length $2k+1$, each odd pair allows at most one positive root spoke and each even pair requires at least one by triangle splitting. Thus at most one endpoint has a positive spoke. If exactly one does, all consecutive spoke signs alternate, by equality in the two counts.

## 3. Comparing without matching colours

Choose any inclusion-maximal triangle-free $F$ with
$$
 F_1\subseteq F\subseteq F_1\cup F_2 .
$$
It is a side since $F_1$ hits every triangle. Let $B=F_2\setminus F$, $A=F_1\setminus F_2$. Every $b\in B$ belongs to a triangle with two edges of $F$ by maximality. At least one of those two edges belongs to $A$ by triangle freedom of $F_2$. Call this a blocking triangle for $b$. All these tests are on $D$.

Apply §2 to **both arms with the same $F$**. The following alternatives use the witnesses and tops on these paths.

1. An odd edge $e$ is the sole $F$-edge of a triangle. It belongs to $F_1$ since $F_1$ hits that triangle. Unless this very triangle certifies $e$ as sole edge in both sides, one of its two missing edges $b$ belongs to $B$. Follow $b$ to a blocking triangle and an edge $a\in A$ there. These are distinct triangles since the first has only one $F$-edge. Moreover $a\ne e$ since two adjacent edges determine their triangle. In particular an odd edge absent from $F_2$ requires **three distinct** disagreements $e,b,a$.
2. Every chosen even top is a top for $F_1+h$. It is a joint top unless its projection contains both ends of some $b\in B$. Then the same projection contains a disputed edge with a blocking triangle. The third vertex of that triangle is outside the projection. Even when the pair itself agrees, the failure can be elsewhere in the selection.
3. If $F_1\cup F_2$ is triangle-free, $B$ is empty. Thus each arm has a path with common positive minority triangles on odd edges and joint tops on even edges. Each even edge is missing from both and has a minority triangle for the union. If $F_1\cap F_2$ also hits every triangle, that triangle certifies a negative minority in at least one original side. Indeed at least one other edge is common, and the last edge is present in some side.

The third conclusion does not identify a negative minority in both signings. For example one other edge can be common and the last present only in the first side. The simultaneous tests in §2 still apply separately in each original side. All assertions can be repeated in reverse order and with independent sign choices.

**Two-wing count on each projected top.** Write $d=[h\text{ used}]$, so $|S|=s-d$. For $i=1,2$ let $I_i$ be any independent subset of $K_i[W_i]$ with no $K_i$-edges to $S$. Then
$$
 |I_1|\le 1+d,\qquad
 |I_2|\le 1+d+|J_2(S)\cap I_2|,
$$
where $J_2(S)$ consists of wing vertices witnessing an edge $b\in B$ inside $S$ with **both spokes negative** in the second signing. Thus every excess vertex charged in the second wing is a minority witness there for a blocked discrepancy. The same bounds apply to **every** clean top used, with the same $S$ on both wings. In particular for a joint top, when $d=0$ the available vertices in each wing form a clique of size at most two in its side. When $d=1$ there are at most five, since among six vertices a triangle-free graph has an independent triple (take a vertex of degree at least three, or use the complement).

For the proof, $S\cup I_1$ is independent on the first full side. In the second remainder, $S$ is ambient-safe and no selected bare edge can involve $I_2$. A triangle involving at least two wing vertices is excluded by the independence and noncontact assumptions, since the side hits that triangle. A triangle with one wing vertex needs both spokes negative and its base in $F_2$, necessarily in $B$. Removing $J_2(S)\cap I_2$ therefore leaves an ambient-safe set of size at most $q=s+1$. This proves the count.

Neither $y$ nor $l$ can witness a base in $D$ in its wing. For a base in the other arm's link even the wing root is impossible since it misses the $R$ end. Thus a charge on that base has only the four private labels available.

## 4. Where disagreements can run

Choose the two full signings to minimize $|F_1\triangle F_2|$ on $D$, allowing global sign reversal. A minimum exists. This choice does not assume the minimum is zero. Simultaneously reversing both signs or exchanging the order preserves minimality.

Use the disputed edges (the symmetric difference) as vertices of a directed graph. Say an edge is pinned at wing $i$ if it is minority in signing $i$ on a triangle whose third vertex is in $W_i$. For each triangle in $D$ use these rules.

* With two disputes, direct an arc from the first signing's minority to the other disputed edge.
* With three disputes, join the minority to each other edge in **both** directions.
* With fewer disputes, add nothing.

With two disputes their signs in the first signing are opposite. Otherwise one of the two signings would be constant on the triangle. The minority passes from one dispute to the other. With three, the whole triangle reverses. Thus each arc changes sign in either signing and exchanging the two signings reverses the graph.

**Transport of disagreements.** Every dispute can be reached from a wing-2 pin and can reach a wing-1 pin, allowing length zero. In particular every directed arc lies on a directed walk between the two wings.

To prove reachability of a wing-1 pin, take all disputes reachable from a given one. If none is pinned at wing 1, change the first signing on just these edges to the second signs. Triangles meeting the wing have at most one changed edge and stay split by absence of pins. A triangle with one dispute stays split by validity of both signings. With two disputes, flipping just the old minority would be bad, but the arc forbids that choice. With three disputes the connected bidirectional rule ensures all or none change. This reduces the distance, a contradiction. Reverse the roles for the other reachability assertion.

This proof also shows that **every forward-closed set** gives a valid intermediate signing on the marked edges of $D$ when flipped in the first signing. Keeping every edge outside $D$ fixed in the first signing, extension fails exactly when the flip changes a wing-1 pin. For the second wing with its original spokes the analogous obstruction is a wing-2 pin left unchanged from the first signing. The change rule is sufficient on $D$ and need not list every admissible change inside a fully disputed triangle. On triangles with at most two disputes it is exact. In particular §2 applies again on each intermediate side with the host bare edges kept.

Here is how the directed graph localizes §3.

* Every blocking triangle there gives an arc $b\to a$. With two disputes the third edge is common positive and $b$ is first-signing minority. With three, $b$ and $a$ have opposite signs so one is minority.
* When the odd edge $e$ is itself absent from $F_2$, its first triangle gives $e\to b$. Thus the three distinct disagreements in §3 form a directed segment $e\to b\to a$, contained in a walk from a wing-2 pin to a wing-1 pin.
* For a top failing to transfer, a blocking arc starts at a pair inside $S$ and ends at an edge leaving $S$. For every excess label counted by $J_2(S)$ the starting dispute can be taken pinned at that very label. At the other end of the walk there must be a minority witness in the opposite wing.
* In particular, if no such directed segment of length two on three distinct vertices exists, every odd edge on the paths in §3 belongs to both sides. This alone need not make its minority witness common.

There is a related test independent of the disputed edges' locations. For a closest pair, if there is no directed walk of **positive** length from a wing-2 pin to a wing-1 pin, there are no arcs. Then each triangle has at most one dispute, so both the positive union and the negative union are triangle-free. Indeed a triangle in either union would require at least one edge exclusive to each signing. Hence §3 gives the joint conclusion on both arms for both simultaneous sign choices, even if isolated disagreements remain. Each isolated dispute must be pinned in both wings.

## 5. Allowing conflicts away from the arm

Fix $F$ from §3 and an arm. Suppose a set $X$ outside $V_r$ meets every edge of $B$ and is independent in $F$ with no $F$-edge to $V_r$. Then §2 gives a path with **joint tops** on every even step, since they avoid $X$. If also no edge of $B$ joins $X$ to $V_r$, every odd minority triangle is shared. Indeed any offending $b$ in the first triangle of §3 would have an endpoint on that odd link edge and another in $X$. Different arms may use different $X$ for the same $F$.

More generally one can test directly on $F_1\cup F_2$. Let $B_0$ consist of the second-side-only edges lying in triangles of this union. Every maximal choice in §3 has $B\subseteq B_0$. Thus an independent hit of $B_0$ outside and anticomplete to $V_r$ in the union suffices for both conclusions. This is a conditional exclusion test. For instance, under that hit hypothesis, if directing common positive minority edges forward and jointly live link pairs backward leaves no path on even one arm, the both-signable case is impossible. The hit concerns disputed edges, not the auxiliary guard on the selections of Bare §2.

**First remaining obstruction.** The paths and the two-wing counts could all hold on compatible selections. Alternatively, a failure of joint transfer may be supported by blocking triangles and directed walks with genuine minority pins at both ends, without the independent hit above. No argument here rules out both alternatives or proves that the closest signings coincide. These are structural deductions without a new finite-order search, numerical conjecture or compiled Lean claim. The source dependencies and first-failure assumptions are those of the [main note](README.md).

## 6. Local replay

From the repository root run the standard-library check with assertions enabled.

~~~text
python -B RamseyRelative/Parallel/120-domains/wing_rules.py
pairs by disagreement count 6 12 12 6
closed flips 78 blocking arcs 18
~~~

[wing_rules.py](wing_rules.py) enumerates the six nonconstant assignments on a single triangle in each signing. It checks reversal, validity of forward-closed flips, necessity of closure through two disputes, and the blocking arc for every permitted intermediate two-edge subset and choice of the first-side-only edge. Counts include the choices of assignments and subsets. This checks local rules only. Reachability, path restoration and the two-wing count are proved above.
