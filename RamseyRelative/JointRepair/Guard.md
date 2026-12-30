# Three simultaneous guards and a fourth returning label

Keep the notation of [Bare](Bare.md). The construction of §1 works at any cap. It uses two more places in the same fifteen-site graph where contacts can be added safely. Section 2 gives a separate test at cap $C-3$, including when $J$ is nonempty. [GuardFamily](GuardFamily.md) shows why the extra contacts matter. The local hypotheses alone do **not** ensure that a single independent set can hit the compulsory selections.

Let the six roots in order be $x,u,y,v,w,l$, with hub $a$. The paid rows for $yv,wl$ delete fifteen vertices together, leaving $D$. Write $p$ for the private bare neighbour of $u$ on the opposite crossing, $H=D\cap T_{vw}$, $T=D\cap T_{ux}$, $J=H\cap T$, $Q=T\setminus J$, and $R=D\setminus(T\cup\{p\})$. In the five-tip case $|T|=4$. Write $A=R\cap T_{uy}$, $B=R\cap T_{xl}$ when $J$ is empty. For general $J$ use the enlargement in [Bare §2](Bare.md). All support tests below use the stated domain, with the original graph denoted by $G$.

## 1. A uniform transfer with a choice of four old labels

Take the graph of [Twenty §1](Twenty.md) with the first four groups only. For a site $i$ let $U_i$ be its final row of exterior neighbours. Keep the prescribed contacts and permit any additional ones such that each row is independent and adjacent sites have disjoint rows. The first four group masks are $192,52,3840,28672$ for $A,B,H,Q$ respectively. Retain the ordinary root guards

| Root | Guard |
|---|---|
| $y,l,v$ | empty |
| $w$ | $H$ |
| $u$ | $A\cup H\cup Q$ |
| $x$ | $B\cup Q$ |

Assume the [three coverage tests](Reopening.md) for this table. In the setting of [Bare §2](Bare.md) the two paid pairs give the first two rows. With $H,Q$ missed, $u$ can only conflict via $A$. At $x$, any supported link edge from $J$ to a contact outside $H,Q$ is guarded by the enlargement of $B$. There is no bare spoke at $x$ and the other crossings are guarded as in Bare.

Define
$$
 K=U_6\cup(U_0\cap U_3)\cup(U_{12}\cap U_{14}).
$$
It contains $A\cup Q$. Suppose **any four distinct labels** outside $D$ form a safe quartet and pass the same coverage tests with common guard $K$. Equivalently one checks the following sufficient conditions against the original host.

* All their bare contacts in $D$ lie in $K$.
* In each of their links on $D$, every edge with a witness in $D$ meets $K$.
* Every exterior tip of an edge within the quartet lies in $K$.

Then keeping $G[D]$ and installing the fifteen sites with these rows preserves the safe cap and clique exclusion, with strictly fewer marks. For $|D|=|R|+5$ this recovers **twenty** vertices over $R$.

**Proof.** No site meets a triangle. A safe selection projects to an intrinsically safe set on $D$ and an independent list of sites. A group used by the list guarantees that its exterior class is missed.

If the list uses the $H$ group, return $y,l,v,w$. With the $Q$ group unused the list has length at most four. With $Q$ used, add $u$ if the $A$ group is used and $x$ if the $B$ group is used. This pays by the profile of Twenty. If $H$ is unused, the length is at most four and $y,l,v$ suffice up to three. For four, the $Q$ group must be used. If $B$ is used too, add $x$.

The only remaining lists use four sites outside the $B,H$ groups. Their underlying sets are
$$
 \{0,3,6,12\},\quad \{0,6,7,14\},\quad
 \{0,6,12,14\},\quad \{1,3,6,12\}.
$$
Every one uses site 6, meets $\{0,3\}$ and meets $\{12,14\}$. The exterior selection therefore misses $K$. Return the quartet. In all cases the original cap pays for the selection. All output marks are old marks in $D$, and the marked edge $yv$ has disappeared. $\square$

[SplitSites.lean](SplitSites.lean) proves the forced incidences by the independent-set recursion. [Guard.lean](Guard.lean) proves `Erdos151.Mixed.Guard.recover_guarded` from the explicit hypotheses in `Guard.Rows`, including the order count, clique exclusion, cap and strict drop in the oriented mark count. The finite lists themselves are also enumerated in [guard.py](guard.py). The applications to particular price rows below are paper arguments.

### The hub test

Assume first $J=\varnothing$. The quartet $a,x,y,w$ is safe. Its three roots are independent and the hub spokes are marked by the cycle. Off $Q$, each root has an independent marked neighbourhood on $D$ and there is no edge between those three roots. The hub misses $p,H,Q,A,B$ by clique exclusion on the cycle edges. Thus it suffices to cover
$$
 Z=N(a)\cap D
$$
by three disjoint independent sets $S_6,S_0,S_{12}$ where $S_6$ misses $N(A)$ and $S_{12}$ misses $N(Q)$. Put $S_6$ at site 6, $S_0$ at both 0 and 3, and $S_{12}$ at both 12 and 14. The disjointness and the two anticompleteness tests ensure legality. It even suffices to cover just the bare hub contacts, common contacts with $x,y,w$, and a vertex cover of the supported edges of the hub link. In particular the test accepts nonindependent unions of contacts.

Here is a necessary obstruction in a first failure. For **every** independent $S\subseteq Z\setminus N(A)$, the graph on $Z\setminus S$ must contain an odd cycle or an odd path between two vertices of $N(Q)$. Otherwise take $S_6=S$ and two-colour each remaining component with all of its $N(Q)$ vertices on the unrestricted shore. One can always try $S=Z\cap N(y)$ since $A$ and these contacts belong to the independent neighbourhood of $y$ on $D$. The analogous statement interchanges $A,Q$. With $J$ present the quartet still works if every additional supported conflict at $x$ between $J$ and its other contacts is covered by $K$. In that case use the actual $K$ in the three tests, including any enlarged $B$.

### Spending the lost hub marks

There is a further paper variant when $J=\varnothing$. Start with the three sets above, requiring them to cover all bare hub contacts and common contacts with $x,y,w$. Let $Z'$ be the unguarded part of $Z$. Take $P$ to consist of the nonisolated vertices of $G[Z']$. If $P$ is anticomplete to $A\cup S_6$, add **all** of $P$ to site 6, allowing marked spokes.

The only new triangles involving a site use 6 and an edge of $G[P]$. There is no four-clique since $G[Z]$ is triangle-free. Spokes in the original rows remain bare. Each promoted old edge already had ambient witness $a$, and each new marked spoke $6z$ is paid for by the distinct deleted mark $az$. The mark $yv$ is still lost. The old part of a safe selection is now known to be ambient-safe. This suffices for the ordinary restoration here because with $J$ empty the original root rows guard even unsupported link edges. For the exceptional four sets, the selected site 6 forbids every selected pair forming an edge in $G[Z']$. The other conflicts at $a$ were covered, so the same quartet returns. This argument uses the unedited exterior. The Lean theorem above uses independent rows throughout.

### Competing private tips

For $J=\varnothing$ consider any private tip $t$ of $wl$ seeing $v$. Such a tip is forced in a minimum-marked failure by the two unit costs at $vw$ and [Reopening §2](Reopening.md). Use $x,y,v,t$ as the quartet. Indeed $t$ lies off both $X_i$ and $X_j$, so $x,y,v$ return with $t$ even to the empty selection. More explicitly, $y,v$ have independent marked neighbourhoods outside $X_j$ and $x$ has one outside $X_i$. Since $x$ misses $p$, reopening $p$ adds no neighbour at $x$. No chord $xv$ has a tip outside the two rows. Thus on missing $A,Q$ the only remaining test is safety of adjoining $t$ to the exterior selection itself. The point $t$ misses $H$ by clique exclusion at $vw$. Its contacts in $B$ are marked via $l$.

Put $W=R\setminus(A\cup B\cup H)$, $Z_t=W\cap N(t)$. On $Z_t$ look for three independent sets as in the hub test. Their union must contain all bare $t$-contacts and every $z\in Z_t$ forming a supported edge with a member of $B\cap N(t)$. The union must also meet all supported edges in $G[Z_t]$. This suffices by the preceding paragraph. It is a finite colouring and covering problem with no cap parameter. For instance a proper three-colouring of $Z_t$ suffices if colour one misses $N(A)$ and colour three misses the forced vertices just listed. Use colours one and two as the guards at 6 and at $0,3$, leaving colour three unguarded. The same quartet criterion applies to every other deleted label with its actual conflicts. These tests need not yield a common colouring.

## 2. Two additional vertices at cap three lower

This argument uses the smaller-cap comparison. It permits marked spokes and shared tips, and never needs a numerical Ramsey value. In the first failure $n=M(C)+1$ with $\Delta_3\ge13$, the two paid rows leave
$$
 |D|=n-15\ge M(C-3)-1.
$$
It therefore suffices to add **two** vertices to $D$ at cap $C-3$. One new vertex sees exactly $H$, the other has a chosen row in the link of a root $r\in\{u,x\}$. The new vertices are nonadjacent, so their rows may overlap.

For $r=u,x$ take respectively $c=y,l$. In the bare five-tip case put
$$
 L_r=G[D\cap N(r)],\qquad
 F_r=(D\cap T_{rc})\cup\{z\in D:rz\text{ is bare}\}.
$$
Let $M_r$ consist of those edges of $L_r$ that have a common neighbour in $D$. This is a subset of link edges, unrelated to the Ramsey function $M(\cdot)$. The set $F_r$ is independent. The only bare contact is $p$ at $u$. The two shores of $L_r$ are $T$ and the remaining contacts. Indeed $T$ is independent, the old contacts in $R$ are independent, and $p$ is isolated at $u$ and misses $x$. No other crossing at $r$ with the four paid roots has a tip in $D$.

**Necessary paths.** At **both** $r=u$ and $r=x$ there is a simple odd path of length 3, 5 or 7 in $L_r$ from an old tip of $rc$ in $R$ to a point of $Q\cap N(c)$. Every even-numbered edge on this path belongs to $M_r$, numbering from one. In particular, on each arm there must be both a tip in $T$ seeing $c$ and a different tip in $T$ missing $c$. All these conditions use the same four points of $T$ and the same domain of support.

**Proof.** Suppress the index $r$. Starting at $X=F$, repeatedly set
$$
 Y=N_L(X),\qquad X\leftarrow X\cup N_{M_r}(Y)
$$
until stable. If $X$ is independent, attach the second site to $V(L)\setminus Y$. All its spokes to $X$ are bare. The new graph is $K_4$-free since the second row is a subset of an old neighbourhood and the first is independent. Old edges promoted to marks by the second site were already marked in the ambient host via $r$. Hence any safe selection restricts to an ambient-safe one.

Return $y,l,v$ always, adding $w$ when the first site is used since it excludes $H$. When the second site is used, add $r$. Its bare contacts and its crossing tips are excluded by the bare spokes on $F$. If two selected contacts of $r$ form a link edge, they cannot both belong to the copied row, since this makes a triangle with the site. An endpoint in $Y$ leaves the pair with no site witness, so it must be supported inside $D$. The other endpoint then lies in $X$, impossible. These are all conflicts. The two sites thus give cap at most $C-3$, contradicting smaller-cap comparison.

If $X$ contains an edge, concatenate two walks reaching its endpoints from $F$ with this edge between them, traversing the second walk backwards. This gives an odd walk between forced contacts, with every even step supported. Repetitions can be deleted in even-length segments by bipartiteness. Conversely the even prefixes of any such path reach $X$ and its final edge lies within $X$. Its ends lie on opposite shores, and $p$ is isolated. A tip in $J$ cannot see $y$ or $l$. This gives exactly the stated endpoints. Length one is excluded by independence of $F$, and at most four vertices lie on the $T$ shore. $\square$

For the fixed universal restoration rule the closure is exact. Every forced contact needs a bare spoke at the second site, as seen by selecting that site with the offending contact alone. Every neighbour of such a contact in $L$ must be omitted from its row. If an omitted point has a supported neighbour, that neighbour needs a bare spoke, by selecting the site and the two ends of that supported pair. This forces the entire closure. A different choice of which roots to return may avoid this obstruction.

[paths.py](paths.py) compares the closure, a simple-path search and direct testing of all candidate rows on bipartite links with three vertices per shore. It varies the forced set up to relabelling and the support flags independently. Realizability of every flag pattern is unnecessary.

## 3. A rank constraint when no independent guard succeeds

Use the original unedited exterior and the minimum-marked first failure, allowing shared tips. Put
$$
 U=B\cup H_0\cup J,\qquad W=R\setminus(A\cup B\cup H_0),\qquad
 X=W\cap N(U),\qquad W_0=W\setminus X.
$$
Write $\rho$ for maximum size safe with ambient marks, $g=\rho(U)$ and $r=\rho(W_0)$. The graph on $U$ is bipartite with shores $B,H_0\cup J$. Thus $g$ is the independence number of its bare-edge subgraph. Let $g_*$ be the largest size of a selection meeting both shores in which every chosen $b$ shares a neighbour in $D$ with $p$ and with every chosen member of the other shore. Such a selection is automatically ambient-safe. The strengthened trace in [Bare §5](Bare.md) guarantees at least one. Write $q=C-4$.

First $r+g\le q$. Combine ambient maxima on the two anticomplete parts $W_0,U$ and return $u,y,l,v$. The crossing $uy$ is avoided. At $u$ the contacts on $U$ are contained in the independent crossing tips $H_0\cup J$, and the contacts on $W_0$ are independent by the old row. They cannot conflict across the parts. The three paid roots return as before.

For **each** independent $I\subseteq W$, use $I$ as the auxiliary guard in Bare §5. The forced selection minus $p$ has size $q$ and splits over $W_0\setminus I,X\setminus I,U$. Therefore
$$
 \rho(W_0\setminus I)+\rho(X\setminus I)\ge q-g_*.
$$
In particular, with $d=q-r-g_*\ge g-g_*\ge0$,
$$
 |X|\ge d+\alpha(G[X]),\qquad
 |X|\ge \Delta_{4+g_*+d}-15-|A|-|Q|-|U|.
$$
The first inequality takes a maximum independent set of $X$ as the guard. For the second use $|W_0|\le M(r)$ by smaller-cap comparison, and $n=16+|A|+|Q|+|U|+|X|+|W_0|$. If $X$ is independent then $d=0$, $g_*=g$, and the trace avoiding $X$ consists of simultaneous maxima on $W_0,U$. Thus losing even one unit to the common-witness conditions forces an edge in $X$.

## 4. Scope

The two-site test excludes a configuration by smaller-cap induction. The quartet test instead supplies the same-order decrease in marks without invoking any Ramsey gap. Failure of one test does not establish failure of the other. A remaining first failure needs both alternating support paths and a failure of **every** applicable quartet. The strengthened example of [GuardFamily §4](GuardFamily.md) passes both path tests with the same witness on both arms and still admits the hub quartet. No argument here forces a quartet whenever both paths occur. The ten with fewer than five tips, and the unrestricted relative comparison for all caps, remain separate.
