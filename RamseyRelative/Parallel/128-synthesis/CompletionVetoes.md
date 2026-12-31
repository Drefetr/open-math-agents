# Forcing completions while withdrawing contacts

The [two-site demand families](TipRecords.md#5-realizing-arbitrary-demand-families-below-order) can be arbitrary below Ramsey order. We can bypass the two-site partition entirely. Modify $u$ sites first, then use the fact that the resulting graph is **at maximum order**. Every unused pool label has to occur in a maximum of this same graph. Restoring some missing labels gives a tight selection of the original remainder avoiding all the prescribed vetoes.

In particular the realization of arbitrary demands admits a direct gain, even after giving every label a common neighbour with every compulsory point of the second region. The price argument uses no bound on the number of demands.

## 1. The full-order construction

Use the [price setup](CommonWitnesses.md#1-a-finite-order-formula) at zero slack. At the least failing cap $C$ let $G$ have maximum order $n=L(C)$, set $c=C-d>0$, and let $N=L(c)$, equal to $M(c)$ for $d>0$ by smaller-cap comparison. Take an induced remainder $H$ of order $N-u$, $u\ge1$, and a pool $A$ with $|A|\ge u+1$. In $H$ forbid its intrinsic bare edges and triangles. Assume
$$
          C-|U|\ge d+q
          \qquad (U\text{ safe in }H,\quad 0\le q\le\min(u,|U\cap A|)).
                                                                    \tag{1}
$$
Equivalently the opening bill is $n-N+u$ and we need only the linear part of the price. In fact the proof uses just the order of $H$, its four-clique exclusion, (1), and the upper bound $N$ at cap $c$.

Fix any $u$ labels $F\subseteq A$. Give each $i\in F$ an independent list $V_i$ outside $A$, with the lists pairwise disjoint. Write $V=\bigcup V_i$. Start with full twins $i'$ of $F$, including all edges between copies over original edges. Allow each copy to lose its contact to at most one old point outside $A$. Then install bare contacts from $i'$ to its list. Require these contacts to be bare in the final graph $Q$.

A convenient sufficient test on $H$ is
$$
      D_i=N_H(i)\cap N_H(V_i),\qquad D_i\cap A=\varnothing,
                     \qquad |D_i|\le1.                               \tag{2}
$$
Delete the contact to $D_i$ when present. No list point is in $D_i$ by independence. No original point remains a common neighbour on a prescribed contact. A copy serving as a common neighbour by old adjacency would project to a member of $D_i\cap F$. Two incident prescribed contacts cannot form a triangle because the lists are disjoint and each is independent. Thus (2) works even for lists of unbounded size, including contacts already present.

**Theorem.** The graph $Q$ has order $N$ and safe rank $c$. Every maximum of $Q$ containing any label of $A-F$ uses **all** $u$ copies and avoids $V$. For every $x\in A-F$ there exists a safe set $T$ in $H$ with
$$
                  |T|=c-u,\qquad F\cup\{x\}\subseteq T,
                              \qquad T\cap V=\varnothing.            \tag{3}
$$
The maxima for different $x$ may differ. Any further unused pool labels in one such maximum are preserved together in its own restoration.

**Proof.** Any triangle of $Q$ uses only projected edges of $H$. Thus there is no four-clique, old bare contacts stay bare and the old part $U$ of any safe selection is safe in $H$. Write $J\subseteq F$ for its selected copy labels, $j=|J|$. In $U\cup J$ represent members of $U$ by originals and those of $J-U$ by copies. Delete from $U$ the lost neighbour of each represented copy if present. At most $|J-U|$ old points are deleted, all outside $A$. The resulting $T$ contains $J$ and $U\cap A$, with $|T|\ge |U|$. It is safe in $H$. Any original triangle on its labels would still have all contacts in the selection, and any original bare edge there would still be present without a tip. This is the one-loss restoration principle of [DoubleLosses](DoubleLosses.md), applied directly to the projected set.

Now (1) gives $|U|+j\le c$. If equality holds, $|T|=|U|=c-j$. Thus every selected copy with absent original must have lost a neighbour actually present in $U$, and those neighbours are distinct. In particular if $j<u$ then $T\cap A=J$, so no unused label occurs. If $j=u$ the selected copies forbid the whole of $V$ and the restoration adds no list points.

Finally every vertex of any graph of order $L(c)$ and cap $c$ belongs to a safe $c$-set. Add a full twin at that vertex. By maximum order a safe excess exists, and projection forces both representatives and a safe $c$-set through their label. Apply this to $Q$ to obtain (3).

For the one-short graph of [TipRecords, Section 3](TipRecords.md#3-exact-demands-at-zero-slack) there is a useful translation. Fix $u-1$ fillers $F_0$ and unused $x,y$. Use $F=F_0\cup\{y\}$ in (3). Lifting $T$ on just $F_0$ gives a safe $(c-1)$-set through **both** missing points in the original one-short graph, avoiding $V$. This is the largest possible size there through either point. The vetoes can depend on the pair.

## 2. A Hall obstruction for compulsory exterior points

For any $S\subseteq A$ of size $u+1$ let $\mathcal T(S)$ be the safe $(c-u)$-sets of $H$ containing $S$. This family is nonempty by (3). In fact (3) allows lists at **all** labels of $S$ simultaneously. Install all $u+1$ copies with the same rules. The order is $N+1$ so some selection exceeds $c$. The restoration above rules out $j\le u$. With $j=u+1$ the old part has size at least $c-u$, and (1) makes the restoration exact. It contains $S$ and avoids all lists. Again the missing originals require distinct losses, so a shared withdrawal point permits at most one of its users to occur without its original.

Consequently if $Z\subseteq V(H)-A$ hits $\mathcal T(S)$, no injection $Z\to S$ can use only pairs satisfying (2) for singleton lists. By Hall there is a nonempty $Z_0\subseteq Z$ and a common set $S_0\subseteq S$ of at least $|S|-|Z_0|+1$ labels such that **every** pair in $S_0\times Z_0$ has a common neighbour in $A$ or at least two distinct exterior common neighbours. This uses no independence of $Z$. In particular, a single compulsory exterior point anticomplete to $A$ must have two different length-two paths to **every** label of $S$.

The result applies directly to any graph $P$ of order $L(c)-1$ and rank at most $c$. Take $u=1$, $d=0$, $C=c$, $H=P$, and $A$ any set of labels missed by every maximum of size $c$. Condition (1) is automatic. Any two such labels have a common safe $(c-1)$-set surviving the two prescribed veto lists. Even for a single missing point there is a safe $(c-1)$-set through it. Otherwise adding two full twins would preserve cap at order $L(c)+1$. Equivalently, existence of a one-short graph with a missing point is equivalent to existence of a maximum-order graph with two identical open neighbourhoods. Double the missing point for one direction. For the reverse delete one of the twins. A surviving safe $c$-set through the other could take both in the parent, a contradiction. This equivalence alone does not rule out twins.

One can also group points in (2). For instance an independent transversal of the completions cannot be partitioned into $|S|$ lists with one common exterior loss per list and no internal losses. Large multiplicities at one exterior point do not by themselves prevent this operation.

## 3. One maximum for the remaining obstruction

Return to the graph $Q$ with $u$ sites and its fixed vetoes $V$. Choose $X\subseteq A-F$ and an independent $Z\subseteq V(H)-A$ disjoint from $V$. Suppose every completion in (3) for each $x\in X$ meets $Z$. Then every maximum of $Q$ containing any point of $X$ meets $Z$, since restoration adds only pool labels.

The following simultaneous test uses [the companion argument](CompanionForest.md#2-a-joint-inclusion-and-avoidance-bound) without any edge or mark tie-break. Use neighbourhoods in $Q$. Choose an independent $I\subseteq X$, put $D=(N(I)-Z)\cap N(Z)$, and trim
$$
                        J=N(I)-(Z\cup D\cup E)
$$
by any additional set $E\subseteq N(I)-(Z\cup D)$ so $J$ is safe and all bare neighbours of labels of $I$ in $J$ are isolated there. Then **one** maximum $W$ of $Q$ misses $Z\cup X$ and for every nonempty $B\subseteq I$ satisfies
$$
             |W\cap N(B)\cap(D\cup E)|\ge |B|+1.                     \tag{4}
$$
In particular if $E$ is empty the same selection supplies distinct common neighbours with $Z$ after forbidding any one point. If $Z$ is anticomplete to $F$ these witnesses are old vertices, since no copy sees $Z$.

Indeed add a new vertex on the safe row $J\cup Z$. This creates no four-clique or new tip on an old bare edge. An excess supplies a maximum $W$ missing $Z$ and hence $X$. Each blocker on $W$ of an $i\in I$ must touch $D\cup E$. A bare neighbour in $J$ would be excluded by isolation, and a blocker pair inside $J$ would give a forbidden triangle at the new point. Delete the points counted in (4) and insert $B$. Independence permits simultaneous insertion. The result must have size strictly below $c$ since it avoids $Z$ and contains a point of $X$. This proves (4). The same proof allows one arbitrary point per blocker in $D\cup E$ to be chosen and only the chosen points counted.

Conversely, if (4) is impossible then there is an actual completion escaping both $V$ and $Z$ for **some** requested label in $X$. No step assumes that separate maxima through different labels coincide.

## 4. Bypassing the arbitrary-demand control

Use [the two regions of TipRecords](TipRecords.md#5-realizing-arbitrary-demand-families-below-order) at any $k=u\ge1$ with any two nonempty demand families there. Write $C_0$ for its cap, $A$ for its $k+1$ labels and $R$ for the independent second region. In that construction every safe selection of size $C_0-k$ containing $A$ contains **all** of $R$. Indeed the first region loses at least $2(k+1)$ from its maximum contribution. With the whole pool present the second region attains the bound only using every point. Mixing the regions cannot tie, since dropping a terminal of a violated incompatibility improves the count after optimizing path interiors and keeps the pool pattern.

Even the following modification admits a gain. Add a point $w$ seeing all of $A\cup R$ and give it a private leaf. This adds just the triangle $wxy$ on the unique pool edge, already marked. It changes no old conflict and increases the cap to $C=C_0+1$. The old price $\min(q,k)$ is exact as before by using the leaf. Every tight completion through $A$ still uses all of $R$. Now **every** label and every point of $R$ have distance two with unique common neighbour $w$. Indeed the paths of incompatibility between regions have length three, and no old pool neighbour is adjacent to $R$.

Double all labels and assign the entire list $R$ to one copy. Withdraw just its contact to $w$. All other lists are empty. The test (2) holds and the argument of Section 2 would force any excess to yield a completion through $A$ missing $R$. This is impossible, so the output gains one vertex over the bill $k$. The original unmodified family works with no withdrawal.

This is a separation of operations. In the modification the old demands still obstruct the tip split on $xy$ when they did before. Their earlier witnessing selections can take the private leaf and omit $w$, and the new triangle does not remove any earlier support. The extra tip can be assigned either way. The control remains below first-failure order.

[Finite checks](completion_vetoes.py) exercise the one-loss restoration, the two site counts, the modified contacts and the two-region price. These are symbolic paper arguments. They force returns through points missing from every maximum of the one-short graph, but do not exclude the case where the completions are dispersed or the compulsory sets sustain the simultaneous contacts.
