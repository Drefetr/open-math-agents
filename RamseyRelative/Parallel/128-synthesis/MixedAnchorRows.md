# Choosing full and exclusive rows on the same Ramsey anchor

The obstruction in [SharedBlockerAnchors](SharedBlockerAnchors.md) can cost arbitrarily many sites if every copy loses shared contacts. Keeping every contact can lose just as many. We can mix the choices **within one anchor**, switching linearly many rows each way. A two-clause test suffices in some cases. An exact test also credits unused old labels and works even when every pair of labels within a block violates the two-clause test.

## 1. A fixed installation

Let $H$ be four-clique-free of safe rank at most $r$. Safety excludes triangles and edges having no common neighbour. Partition independent $P$ into $b$ nonempty groups $P_i$. In a triangle-free graph $Q$ of independence $b$ fix independent anchors $a_1,\ldots,a_b$. Use the induced nonanchors, retaining all of $H$. Choose any installed labels $L\subseteq P$ and a set $F\subseteq L$ receiving full rows. All sites $z_x$, $x\in L$, are mutually nonadjacent. In group $i$ set
$$
 N_x=N_H(x),\quad R_x=N_x-N_H(P_i-\{x\}),\qquad
 D_x=\begin{cases}N_x&x\in F,\\R_x&x\notin F.\end{cases}
$$
Give $z_x$ the contacts
$$
 D_x\ \cup\ \{y\in P_i-\{x\}:N_y\cap D_x=\varnothing\}
             \ \cup\ N_Q(a_i).
$$
Exclusive sites see every peer. Full sites leave out peers sharing a neighbour. All peer and template contacts are bare, and the only new triangles are over row edges already tipped by $x$. No four-clique arises and old safety stays unchanged. The order is $|H|+|Q|-b+|L|$. New marks count exactly the sum of the numbers of nonisolates in the induced rows $H[D_x]$.

In each group let $D$ be the graph joining labels with a common neighbour in $H$, writing $D[x]$ for a closed neighbourhood. It includes all labels as vertices, even those without sites.

## 2. Exact price with all old returns

For $T\subseteq V(H)-P$ safe in $H$, a row passes if $T$ avoids its induced isolates and contains no edge of the row. Let $A_i$ consist of **all** labels in $P_i$ whose full rows pass, and $E_i$ of those whose exclusive rows pass. Every subset $B_i\subseteq A_i$ can be added to $T$ simultaneously across all groups, by independence of $P$. Thus
$$
                 \sigma=r-|T|-\sum_i|A_i|\ge0.
$$
For a fixed old choice $B_i$ there are exactly
$$
 n_i(B_i)=
 \sum_{x\in F\cap A_i}[B_i\subseteq D[x]]
 +\sum_{x\in (L-F)\cap E_i}[B_i\subseteq\{x\}]
$$
sites available before checking the nonanchors. For any independent set $J$ of nonanchors let $U(J)$ be the indices whose anchor has **no** neighbour in $J$. The precise output rank is
$$
 \max_{T,J}\left(
 |T|+|J|+\sum_i\max_{B_i\subseteq A_i}
 \big(|B_i|+[i\in U(J)]n_i(B_i)\big)\right).                  \tag{1}
$$
Indeed all counted sites can coexist, and every selection is accounted for. For fixed tests the constraints on the indicators of $F$ are linear. The tests can be numerous.

For **one group** and $Q$ an edge the cap $r+1$ is equivalent to the following two systems. Suppress group indices.
$$
 \begin{aligned}
 |F\cap(A-E)|- |F\cap(E-A)|
    &\le r+1-|T|-|L\cap E|,                                  \tag{2}\\
 |\{x\in F\cap A:B\subseteq D[x]\}|
    &\le r+1-|T|-|B| \qquad(B\subseteq A,\ |B|\ge2).           \tag{3}
 \end{aligned}
$$
The first is the empty old choice. A singleton old choice $y$ is automatic. The only possible exclusive site is $z_y$, and all full sites have distinct labels in $A$, excluding $y$ if that exclusive site is present. The remaining choices give (3). Taking the nonanchor excludes every site.

In (2) the spare capacity is $1+\sigma$ above $|A|$. A label whose exclusive site fails but whose full row passes contributes to $|A|$ even if it has no site. Switching it to full spends that credit. This sign matters in triangle links, where a formerly marked contact can become isolated in the exclusive row. In a triangle-free host $A\subseteq E$ and every switch weakly helps (2). In (3) it can only hurt.

## 3. A sufficient simultaneous Boolean test

Use a Boolean variable for full status at each installed label. In each group impose the following clauses.

* For each installed edge of $D$, at most one endpoint is full.
* For each pair of installed labels admitting the local exclusive-site certificate of [SharedBlockerAnchors §3](SharedBlockerAnchors.md), at least one endpoint is full. This uses two blocked labels and disjoint blockers among their lists, on at most four old exterior points safe together and passing both exclusive rows. The disjoint blockers may have the same owner.

Satisfiability guarantees cap $r+b$ for every anchored $Q$. To see this, fix a selection. In each group using sites we can spend one unit, since the corresponding anchors together with the selected nonanchors are independent. With no selected exclusive site, every selected full site projects to an insertible label and at most one repeats an old label by the first clauses. With just one selected exclusive site, charge it to the anchor. Its only possible selected old label in the group is its own, so all selected full sites project without repetition.

With at least two selected exclusive sites, no old label of this group is present. Restore full labels freely. For the selected exclusive labels, all blockers can be paid by abandoning one label or dropping one old point. Otherwise two owners give a certificate forbidden by the second clauses, by the triangle-free blocker argument in SharedBlockerAnchors. These operations coexist because every inserted label belongs to $P$ and dropping old points cannot introduce a blocker. This proves the bound. The clauses are sufficient only.

## 4. Both types are necessary in linear numbers

For $h\ge2$ put $p=2h-1$. Take two disjoint copies of $K_{p,h}$ with label sides $P_1',P_2'$ of size $p$. Use their union as **one** group, $r=2p$ and $Q$ an edge. Here $D$ is the union of two cliques, every exclusive row is empty and every full row sees its entire opposite side.

Install all $2p$ sites. If $f_i=|F\cap P_i'|$, the exact answer is
$$
             h-1\le f_i\le h,\qquad f_1+f_2\ge2h-1.            \tag{4}
$$
Indeed in (2) touching opposite side $i$ excludes all its $f_i$ full sites and can contribute at most $h$ points, attained independently. Testing one or both sides gives the lower bounds. For (3) a choice crossing the two label sides has no eligible full site. A choice confined to one side allows all its full sites but at most $p$ old labels and $h$ exterior points. Equality in the latter two counts is simultaneous, giving $f_i\le p+1-h=h$. This proves (4) and $f_1=f_2=h$ works.

Even allowing arbitrary site omissions on the same group, all-exclusive can install at most $2p+1-2h=2h-1$ sites by testing both opposite sides. All-full can install at most $2h$ by the same upper bounds from (3). Mixing installs $4h-2$. The Boolean test fails on the full menu since every pair within a label side has two distinct bare blockers available on its opposite side. This is an operation control below Ramsey order.

## 5. First-failure test

In a maximum-order graph $G$ at cap $C$ take $H=G-N_G[v]$, $r=C-1$. Every safe set of $H$ can take $v$. For every independent $P\subseteq H$ and $L\subseteq P$ of size greater than $\deg_G(v)$, **(2) and (3) must be jointly infeasible**. A solution gains $|L|-\deg_G(v)$ vertices. At equality and minimum marked edge count they remain infeasible with the extra strict linear bound that the new marks cost less than the marks lost. All rows, contacts and capacities come from one remainder. For a general opening at $r+b<C$, (1) at most $r+b$ contradicts smaller-cap comparison whenever $|H|+M(b)-b+|L|>M(r+b)$ using an extremal $Q$.

The [checks](mixed_anchor_rows.py) compare (1)–(3) with intrinsic selections and test the separation. The unresolved issue is finding an affordable opening with a simultaneous assignment at first-failure order.
