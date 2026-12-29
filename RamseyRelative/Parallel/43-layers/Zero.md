# No free labels · when two arbitrary edits can buy the first vertex

This note concerns $g=0$. It explains why the free label in [README §2](README.md) matters. There is **no unedited pair premise** in the lower-bound example.

## 1. Classification without a shared terminal core

Use [README §1](README.md), including blockage, with $W=\varnothing$ and $g=0$. Write $E_i$ as in README §3. A compatible inner gain on $Y_i$ is a triangle-free extension by one vertex of independence at most $k$, with at most one old pair changed inside $Y_i$, such that every prescription used on this layer remains independent. Equivalently an insertion must avoid all pairs within any prescribed top, including the default when used.

**Theorem.** On a fixed side, some gain of one with at most two arbitrary old pair changes exists if and only if at least one of the following holds.

* $E_0\cap E_1\ne\varnothing$.
* Both layers admit compatible inner gains on this same side.

The first condition suffices by README §3. For the second take both inner edits and the union of the two inner rows, with no other contacts. Compatibility excludes triangles with class points. With only $U_i$ present use the outer label count on $U_i,Z,Y_{1-i}$ and the inner extension bound on $Y_i$ with the vertex. With both or neither, the original estimate works since each edited private layer still has rank at most $k$.

**Necessity.** Let $K$ be the final old graph, $R$ the independent new row in $K$. It must hit every independent $C$-set of $K$. Write $U_i-t$ for $U_i-\{u_{i,t}\}$ and use $j=1-i$. An insertion inside a class is impossible since $m-2>1$ common neighbours across cannot all be removed. An insertion $u_{i,t}y$ with $y\in Y_i$ requires the other edit to erase one edge of a common-neighbour path. Indeed $y$ sees both opposite class points of its own auxiliary pair. Thus $t$ must be one of its two labels, say $p$, the other being $q$, and $y$ has exactly these two opposite contacts. The erasure is either $u_{i,p}u_{j,q}$ or $yu_{j,q}$. These statements count common neighbours in the original graph and require triangle-freeness only at the end.

**If $R$ misses $U_i$**, there must be an edit inside $U_i\cup Y_i$. Otherwise blockage on $Y_i$ gives a missed top with $U_i$. If both classes are missed, there is one such edit on each side. The preceding insertion rule leaves only one inner edit per layer, since the required companion erasure is outside both sets. Adding $U_i$ to any independent set of the edited $Y_i$ with or without the new vertex proves the inner extension bound. A prescription containing an inserted pair would create a triangle at its unchanged class point. This gives the second condition.

Suppose only $U_i$ is missed. For each $s$ with $u_{j,s}\in R$, if all incidences from this point to $B_{j,s}$ survive, that set misses $R$ and is independent by triangle-freeness at the contact.

* If an edit inside $Y_i$ occurs, no $U_i$–$Y_i$ insertion is possible with the remaining budget. Each such $s$ would therefore need its own erased incidence, else $U_i\cup B_{j,s}$ is a missed top. So there is a single $s$ and the other edit erases that incidence. Now $U_j-s$, $z_s$ and a disjoint maximum in unchanged $Y_j$ form a missed top.
* Otherwise the insertion $u_{i,p}y$ above occurs with its specified erasure. Again a singleton $s$ in $U_j$ fails by $U_j-s$, $z_s$ and a disjoint maximum of $Y_j$. Every $s$ outside $\{p,q\}$ retains its incidences and $y\notin B_{j,s}$, giving the missed $U_i\cup B_{j,s}$. Both $p,q$ must therefore occur. The incidences at $u_{j,p}$ are intact. Now $(U_i-p)\cup\{z_p\}\cup B_{j,p}$ is independent and missed, since the inserted edge uses the omitted class point.

**If $R$ meets both classes**, two cross erasures give exactly the first test of the theorem by README §3. Consider at most one cross erasure.

For a diagonal projection $\{t\},\{t\}$ the potential top
$$
 P_i=(U_i-t)\cup\{z_t\}\cup B_{j,t}
$$
lies entirely in the original neighbourhood of $u_{j,t}\in R$. At least one incidence from that point into $P_i$ must be erased, since otherwise the top is independent by triangle-freeness and missed by $R$. The two directions require distinct erasures. Thus no insertions occur and both layers are intact. Both target incidences at $z_t$ cannot be erased, since then $U_i$, $z_t$ and any private maximum in $Y_i$ already exceed $C$. Hence $z_t\notin R$, and replacing $B_{j,t}$ in $P_i$ by a disjoint private maximum from blockage gives a missed top.

With one cross erasure and a singleton $\{t\}$ on side $i$ facing a double $\{t,w\}$, the erasure is $u_{i,t}u_{j,w}$. It leaves all incidences from $u_{j,t}$ into $P_i$ intact. The second edit must erase one of those. Again $z_t$ is excluded by $u_{i,t}$ and private blockage completes a missed top.

The last case is two different singletons $p$ in $U_0$, $q$ in $U_1$, using the erasure $u_{0,p}u_{1,q}$. The potential tops
$$
 (U_0-p)\cup\{z_p\}\cup B_{1,q},\qquad
 (U_1-q)\cup\{z_q\}\cup B_{0,p}
$$
are disjoint, so an insertion can spoil at most one. An erasure allowing $R$ to touch one must remove its own target incidence or an incidence from the opposite contact to the displayed prescription. These two lists of erasures are disjoint as well. Thus at least one missed top survives. This exhausts the final edits, including mixed changes.

The step adjoining $z_t$ to a disjoint private maximum uses $W=\varnothing$. A maximum supplied on a shared core by blockage alone might meet neighbours of a guard. The theorem makes no general reduction in that setting.

## 2. A matching three-edit upper bound

Take two nonauxiliary targets $z_p,z_q$ with no surviving core contacts, available from root padding. Insert their edge, erase $u_{0,p}u_{1,q}$ and $u_{0,q}u_{1,p}$, and give the new vertex the four exposed class points. The targets have disjoint old neighbourhoods and the row is independent. With a single class present and the vertex selected, both labels are absent and at most one can pay a target. Neither label is ever charged to a private point, so one is spare. The other counts of README §1 still hold. This upper bound works even with a shared terminal core.

## 3. Exact price three on a live walk with shared roots only

For each private layer use the **entire** terminal set of [32, TwoEdits §§1–4](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/TwoEdits.md) at $d=3,g=0$. Use two copies, identifying just corresponding roots, as in that report. In particular the private building block here already has the two levels in TwoEdits. Its safe cap including the roots is its terminal rank $k$ and it resists all one-edit gains on both sides of every signing. Thus §1's second condition is false. The inner prism and seed links here are different from the ten-clause links of 31.

We give the prescription details also used in [Shared](Shared.md). In one building block let $V_0,V_1$ be its last two classes, with $n$ labels, and let $X_0,X_1$ be the sublayers immediately inside them, of common rank $k'$ and size $b'$. Add $\lambda$ extra targets without core or root contacts, each with its own label and the usual default prescriptions, before using the building block. These are the padding labels in this paragraph. Thus $n=n_0+\lambda$ for a fixed $n_0$,
$$
 k=n+k',\qquad b=2b'+3n.
$$
Take $\lambda>2b'+3n_0$, so $2\lambda>b/2$, increasing it if necessary for $b\ge k+5$. The proof of TwoEdits is unchanged. The extra targets have the same surviving incidences as the final root targets and the default points are outside triangles.

Cover each class point or sublayer point by $V_i$ and the relevant default or assigned top of $X_i$. Cover a target of label $t$ by $V_0$ less its own class point, the target and the prescription at the opposite class point of label $t$. Every such set has size $k$ and is host-independent. In each cover replace all present class points at the $\lambda$ padding labels by their targets, except for the covered point itself. A target already present has no corresponding class point in the cover. These replacements are compatible since the padding targets see just their two class points. Make the same substitutions without exception in the default $V_0$ with the private default of $X_0$. This still uses only points outside triangles.

Each of the $2\lambda$ padding class points occurs only in its own top, with singleton closure off the default. Thus the final two layers can be indexed to make $E_0\cap E_1$ empty. Add the outer classes, auxiliary targets and root padding as in TwoEdits §2 with $g=0$. The shared roots are independent and occur in both inner safe cap bounds. No new mixed triangles arise. With one class selected in a safe set use its own layer **including all roots** for the $k$ part. With both classes or neither sum the two safe bounds. A whole class with its private default attains $C$.

Each remaining root is live in an intact seed. The terminal colouring combines the inner ones. With $h$ the order before final root padding, add $10h$ targets per root with class points as usual. No live nonroot increases its degree, so both score maximizers are roots, as detailed in Shared §1. Until one root remains the first trial fails without consuming a deletion and the adaptive trial deletes a root. The last first trial succeeds. Thus this is an actual three-deletion example on every route. Both conditions of §1 fail and §2 applies. The first gain costs exactly three, with no constraint on the two changes ruled out.

For ten-clause links, [Shared](Shared.md) proves a separate variant, keeping all core guards one level inside the final classes. It also explains what happens if a second set of guards is added at the outer level.
