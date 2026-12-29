# Two ways to keep the order and lower the marked count

Use the [report's notation](README.md). These paper arguments take a minimum-marked first failure with no secondary choice. The constructions themselves work on an arbitrary capped host.

## 1. Rechecking 62 §4 and paying for omitted contacts

Take $D\subseteq A$ of size $k\ge1$ meeting a marked edge. Put $H=G-(B\cup D)$, $T'=T-D$, $X'=X-D$. All safety tests below use **the intrinsic marks of $H$**, even for choices inside $T'$. Its safe sets there have size at most $p=C-y$ by lifting and taking $B$.

Take $y+k$ independent rows $R_i\subseteq T'$ with $E_i=N_H(R_i)\cap X'$. Install independent sites with rows $R_i\cup(X'-E_i)$. Independence of each enlarged row excludes every new triangle. All added edges are bare and no old edge regains support. Require the pure hit of [62 §4][62]. Each safe $(p-r)$-set on $T'$ meets at least $k-r$ row indices for $0\le r<k$.

For nonempty selected site set $J$ write $h=|J|$, $R_J=\bigcup_{i\in J}R_i$, $E_J=\bigcap_{i\in J}E_i$. A safe old part is exactly a safe $Q\cup W$ in $H$ with $Q\subseteq T'-R_J$, $W\subseteq E_J$. With no sites the cap holds by restriction. For $W=\varnothing$ the pure hit is equivalent to

$$
                    |Q|\le p-(h-y)_+.                          \tag{7}
$$

Indeed all indices avoiding $Q$ can be selected at once. For $r\ge k$ their total number is already small enough. For nonempty $W$, the original condition (6) of 62 gives $h+|W|\le y$, sufficient since $|Q|\le p$. Hence the old test is correct. At $y=1$ even one omission violates that condition.

**A weaker contact hypothesis.** For every $J$ one may leave up to $(y-h)_+$ exceptional labels of $E_J$. For each other $u\in E_J$ choose a distinct $t_u\in T'-R_J$ with the following properties.

* The chosen $t_u$ are independent and $ut_u$ is bare in $H$.
* Every $H$-bare neighbour of $t_u$ in $T'$ lies in $R_J$. Every edge on its neighbours in $T'$ that is marked in $H$ meets $R_J$.

The choices may depend on $J$. This includes the old test by using no $t_u$ and also allows arbitrarily many omissions subject to these certificates. In fact, for any $W$ as above, discard $W$ and add to $Q$ the chosen vertices corresponding to its nonexceptional labels. None is in $Q$, by the bare pair with the corresponding label. No forbidden pair or triangle arises by the second condition and independence. The enlarged set avoids $R_J$, so (7) applies to it. Thus

$$
 |Q|+|W|+h\le p-(h-y)_+ +(y-h)_+ +h=C.
$$

This proves the mixed demands, including $h>y$. No contact count bound on a single row is needed if these returns exist. The output loses marks strictly because $D$ met a marked edge. For a single marked deletion the pure hit concerns only $p$-sets, and with the empty rows it shows that at least one such set survives in a minimizer.

## 2. Changing the contacts themselves

Choose $D\subseteq X$ meeting a marked edge. Use $H=G-(B\cup D)$ as above, so $T'=T$. Keep the whole original rectangle $B\times X$. Reinstall the vertices of $D$ with arbitrary independent rows $P_i$ in $H[T]$, no edges to $X-D$, and no edges among themselves. This changes the site graph from §1 to a complete bipartite graph with parts $B,D$. It imposes **no condition at all on the contacts of $P_i$ into $X-D$**.

A new row in $H$ is independent. In the full graph its other neighbours are the twins, anticomplete to $T$. The rectangle is bare since $X$ is independent. Hence all the changed spokes are bare, the only triangles are those of $H$, and no edge of $H$ regains support. This is a strict marked descent if the cap holds.

For $u\in D$, list as **blockers** the singleton old bare contacts of $u$ in $T$ and the pairs $ab$ in its old link in $T$ that are still marked edges of $H$. For $H$-safe $Q\subseteq T$ let $b(Q)$ count labels of $D$ with a blocker contained in $Q$, and let $h(Q)$ count indices of rows meeting $Q$.

**Simultaneous test.** It suffices that $h(Q)\ge b(Q)$ for all such $Q$. Equivalently, take any list of blockers from distinct labels whose union is $H$-safe. That union must hit at least the list length in row indices. These tests only require unions of size at most $2|D|$.

Indeed a selection taking any twin takes no $X$ and has size at most $p+y$ by lifting. Otherwise write its old part as $Q\cup W$ with $W\subseteq X-D$. In $G$ all $|D|-b(Q)$ unblocked old labels can return to this part simultaneously. No pair in $Q$ bare in $H$ can occur and the entire $X$ is independent. In the new graph at most $|D|-h(Q)$ sites of $D$ can be taken. This gives the cap. To see the equivalence use the union itself in one direction, and choose one contained blocker per blocked label in the other. This equivalence is for the domination test. Spare rank may still permit other repairs.

For two labels, each blocker must hit a row and no two blockers from different labels hitting only the same row may have a safe union. In particular the two links need not admit separate independent covers. There is also a useful necessary count in the original minimizer. Erasing any marked spoke $ut$ with $u\in X$ creates an intrinsic safe $(C+1)$-set containing $u,t$. It avoids $B$, and its $T$-part lifts to ambient safety and therefore has size at most $p$. Thus it needs **at least $y$ other contacts in $X$** simultaneously. For each tip $a$ used with $ut$, the pair $ta$ must be compatible with all these other contacts together, because dropping $u$ leaves an old safe set. This observation uses no criticality of a bare edge.

## 3. One marked component with two odd links

Here is a family separating the tests on the same deletion. It lies well below first-failure order. Take $y\ge1$ and $m,n\ge y+1$. For this example denote the cycles in $T$ by $A_0,\ldots,A_{2m}$ and $D_0,\ldots,D_{2n}$ in cyclic order. Write

$$
 P_A=\{A_0,A_2,\ldots,A_{2m-2}\},\quad q_A=A_{2m-1},\quad f_A=A_{2m}
$$

and define $P_D,q_D,f_D$ in the other cycle. Add the two stars $f_D P_A$ and $f_A P_D$. There are $m+y-1$ contacts seeing precisely the first cycle in $T$, $n$ seeing precisely the second, and one $w$ seeing $T-\{f_A,f_D\}$. Add $y$ twins complete to this independent $X$. There are no further edges.

The core $T$ is triangle-free. Every cycle edge is supported by a contact and the stars are bare. The rows of the contacts are triangle-free, giving $K_4$-freeness. All vertices outside $B$ form a single marked component, with $w$ linking the cycles. The two vertex-disjoint bare stars give $\rho_G(T)=2m+2n=p$, attained by omitting the two centres.

Set $C=p+y$. With a full contact of the first type selected, that cycle and all its full contacts contribute at most $m+(m+y-1)=2m+y-1$. With none they contribute at most $2m+1$. The corresponding bounds on the second cycle are $2n$ and $2n+1$. When neither type nor $w$ is selected use the bound on $T$ and the twins. Without $w$ the remaining cases give at most $C$. When $w$ is taken, a cycle with no full contact contributes at most $m+1$ or $n+1$ since its noncentre path must be independent. This again gives $C$, counting $w$. Equality on the shore is attained by all first-type contacts, the odd first-cycle labels and all second-cycle vertices.

Remove one full contact of each type, called $u,v$. All cycle edges retain support, and each vertex of $T$ sees at least $y$ remaining contacts. Thus even for a single nonempty row, condition (6) of 62 would require $1+y\le y$. Empty rows fail the pure hit on the surviving $p$-set. Neither old link has an independent vertex cover, since both are odd cycles.

Use §2 with the two independent rows
$$
                P_A\cup\{q_D\},\qquad P_D\cup\{q_A\}.
$$
The first cycle edges all meet the first row except $q_A f_A$, which meets the second. The reverse holds for the second cycle. If the exceptional first edge occurs, no ordinary second edge can occur since each meets $P_D$ and $f_A P_D$ is bare. The symmetric exclusion also holds. Thus one blocked label costs at least one hit and two cost both. This proves the descent for every $y$. There is no bound here on how many of the other contacts see either new row.

The literal union graph $L$ also has exactly three components, one per full type and one for $w$. Two full contacts of the same type pass the tests. Every other pair exposes a bare star edge. Thus (1) applies as well. The order is $3m+3n+2+2y<2C$, so even disjoint edges give an unrestricted comparison at the same order by restriction. This separates failure of the specified row test from failure of the order comparison, as do the different examples of [38][38] and [62][guards].

[62]: https://github.com/Drefetr/open-math-agents/blob/ceac67b2c8108d0a61ed51ccf066d4833bc597e2/RamseyRelative/Parallel/62-component/README.md
[38]: https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Examples.md
[guards]: https://github.com/Drefetr/open-math-agents/blob/ceac67b2c8108d0a61ed51ccf066d4833bc597e2/RamseyRelative/Parallel/62-component/Obstruction.md
