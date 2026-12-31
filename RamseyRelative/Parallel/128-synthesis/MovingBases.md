# Fixed ownership with a different safe restoration for each cut

**Follow-up.** [Exact direct routing](FullStarts.md) removes the loss per label using one safe neighbourhood at a time and a second capacity constraint in the network.

[MixedConflicts](MixedConflicts.md) gives a sample larger than a maximum. It cannot have two disjoint points per label in any single safe base. Here the **owners stay fixed**. After seeing a proposed payment, choose a safe restoration inside the omitted points of the unpaid labels. Only those present together need to supply the restoration. The smaller-cap theorem gives it simultaneously for every cut.

At a hypothetical least failure of large cap $C$ and maximum order $L(C)$, put $g=\log C/\log\log C$, $h=\lfloor g^{1/8}\rfloor$. Inside any fixed positive-density region we can choose $m=\lceil Cg^{1/8}\rceil$ labels with disjoint lists of original blockers. For **every** choice of the projections below there are at least
$$
                        hm-m-o(m)
$$
direct routes $i,x,y$ with at most $h$ starts per label. All contacts $x$ and terminals $y$ are physically distinct, even across the two roles. Each route has a single actual selection containing $i,y$ and missing $x$. Its deficit is $O(C\log g/g^{3/8})$. The contact is a member of an original blocker of $i$, and $xy$ belongs to an actual mixed forbidden clique. There is no intermediate label.

The quantitative test before rounding is a cut-to-recovery theorem. It also works with preliminary deletions and prescribed seeds. The exponent is chosen for slack.

## 1. Finite construction

Take a four-clique-free graph $G$ of order $n$ and safe rank $C$, with forbidden bare edges and triangles frozen in $G$. Delete any $k$ points to get $H$. Let $I$ consist of $m$ singleton labels in $H$. Give each label request $h\ge1$ and a private pool $P_i$ of neighbours in $G$ outside $I$. The pools are pairwise disjoint. They can include deleted vertices since restoration is in $G$.

For each inclusion-maximal intrinsically safe $S$ of $H$ put $A=S\cap I$, $d_S=C-|S|$. Use only active selections $h|A|>d_S$. Choose $R_i(S)\subseteq P_i-S$ for each $i\in A$. Write $R(B)=\bigcup_{i\in B}R_i(S)$ within this selection. Fix an integer $q\ge1$. Require for every nonempty $B\subseteq A$ that after removing at most $q(h+1)$ points from each of its lists, $R(B)$ still contains an originally safe set of size $(h+1)|B|$. This set may depend on the entire cut.

List every original forbidden clique in $(S-A)\cup R(A)$ meeting **both** parts. For each choose any $x$ in its pool part and $y$ in its ordinary part. Record $xy$ with the witness. Internal cliques of $R(A)$ need no projections. The safe subset will handle them.

Pool these records across the active selections. Use a network from the source to each label of capacity $q(h+1)$, from each label to each of its pool points of capacity one, then along recorded arcs $x\to y$ of capacity $q(h+1)m+1$, then from terminals to the sink of capacity $q$. Use separate nodes for the two roles of an ordinary vertex. Fixed ownership means that **any** unit of flow through $i,x,y$ has a single witness containing its starting label. The starting arc is implicit in the record at $x$.

**Recovery theorem.** For flow value $f$ (maximum), one can attain cap at most $C$ and order at least
$$
                    n-k+hm-\lfloor f/q\rfloor.                      \tag{1}
$$
Thus maximum order forces $f\ge q(hm-k)$.

**Proof.** In a minimum cut take the source-side labels, except discard any having at least $q(h+1)$ pool points across the cut. Call the result $B$. Write $Z$ for the source-side terminals. Then
$$
            f\ge q(h+1)(m-|B|)+q|Z|.
$$
Delete the labels outside $B$ and the points of $Z$ from $H$, and replace every label of $B$ by $h+1$ independent twins. This gives the asserted order. An output-safe set projects to an intrinsically safe subset of $H$ because deletion cannot destroy an old forbidden clique on retained points, and expansion preserves projections. Extend it in $H$ to a maximal $S$. The output size is at most
$$
                |(S-A)-Z|+(h+1)|A\cap B|.                          \tag{2}
$$
For inactive $S$ this fits. Otherwise restore $(h+1)|A\cap B|$ safe points from the source-side lists of $A\cap B$, taking nothing for an empty intersection. No original mixed conflict survives with $(S-A)-Z$, since its chosen $x$ was restored and the high-capacity arc forces its chosen $y$ into $Z$. Thus (2) is attained by a safe set **in the original graph** and is at most $C$. This also explains why we may use a deleted vertex in a restoration.

## 2. Finding the pools at Ramsey order

Use the least failing cap and write $n=L(C)>M(C)$, $M(c)=R(3,c+1)-1$. We use the [classical Ramsey order](https://arxiv.org/abs/1302.6279) $M(c)=\Theta(c^2/\log(2+c))$. No asymptotic independence estimate for four-clique-free graphs is imported here.

In a region of size at least $\eta n$ every subset of size at least $\eta n/2$ has a vertex with $\Omega_\eta(ng/C)$ disjoint blockers inside the subset. A blocker is a bare neighbour or a pair forming a triangle with the vertex. Indeed, if all have fewer than $s$ disjoint blockers, take a maximal packing at each centre and include its spokes to all used endpoints as paid pairs. This pays all bare edges and hits every triangle, using at most $2s$ pairs per vertex. Apply [MixedConflicts (1)](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) with no uncovered triples. Peeling therefore gives a positive fraction of $n$ candidate centres, each with a fixed such packing.

Sample $m$ of the candidates uniformly. By MixedConflicts (3), every original safe set meets this sample in at most
$$
                       a=O_\eta(C\log g/\sqrt g).
$$
Simultaneously each vertex has at most $L=O_\eta(g^{1/8}\log C)$ sampled neighbours. Indeed degrees are at most $C$ by neighbourhood safety. The expected sampled degree is $O_\eta(Cm/n)$ and the chance of at least $L$ is at most $(e\,O_\eta(Cm/n)/L)^L$ by counting subsets. Choose the constant large and union bound over $n\le C(C+1)$ vertices, the latter by greedy independence. Discard blockers touching sampled centres, losing at most $L$ per list.

To fix disjoint pools, split each list into groups of $s_0=\lceil 32L\rceil$ blockers, ignoring the last incomplete group. Pick one uniformly and independently per group. A bad event specifies two intersecting choices in different groups. It has probability $s_0^{-2}$ and depends only on the two group variables. Each blocker meets at most $2L$ other blockers since the lists are internally disjoint and a user of a point is its neighbour. Each event shares a variable with at most $4s_0 L$ others. The symmetric local lemma applies since $e(4s_0L+1)<s_0^2$. Equivalently, with dependency bound $D=4s_0L$ and $u=1/(D+1)$, the event probability is at most $u(1-u)^D$. Induction on the number of avoided events bounds each conditional probability by $u$, dropping neighbouring avoidances from the numerator and paying at most $(1-u)^{-D}$ in the denominator. Thus joint avoidance has positive probability.

Use the same number $r$ of retained blockers at each centre, with
$$
             r=\Omega_\eta(ng/(CL))
                  =\Omega_\eta(C/(g^{1/8}(\log\log C)^2)).
$$
Their endpoints are the fixed pools. For every active $S$ take one omitted endpoint per blocker, possible since $S$ is originally safe. All arguments work for arbitrary choices of the omitted endpoints.

## 3. Paying for all restorations

Set $q=\lfloor r/(2(h+1))\rfloor$. For $l=|B|$ in Section 1 at least $rl/2$ points remain. Since $l\le a$, we have $(h+1)l=o(C)$ and uniformly
$$
             M((h+1)l-1)=o(rl).
$$
Indeed for $l\ge\sqrt C$ the ratio is $O(h^2a/(r\log C))=o(1)$ by Section 2. For smaller $l$ use $O(h^2\sqrt C/r)$. The induced graph on the remaining points therefore has intrinsic safe rank at least $(h+1)l$ by the comparison at smaller caps. Its intrinsically safe sets are originally safe. This proves all restoration conditions of Section 1, without needing any compatibility of independently constructed extremizers. Every active witness has deficit less than $ha$.

At $k=0$ this gives at least $qhm$ integral routes, each pool point used at most once and each terminal at most $q$ times. This multiplicity will allow separation of the two physical roles.

## 4. Removing collisions between roles

Split the units at each label into $h+1$ bins of capacity $q$. Regard the flow as a bipartite multigraph from bins to terminals, with each edge tagged by its distinct physical $x$. Each tag differs from its own terminal. Put each physical ordinary vertex in a random set independently with probability $p=q^{-1/4}$. Keep an edge when its tag is in the set and its terminal outside. The expected count is $p(1-p)f$.

For each bin and terminal the number with sampled tag has binomial distribution of mean at most $pq$. The chance any count exceeds $(1+p)pq$ is at most $((h+1)m+n)\exp(-p^3q/3)$ by the binomial upper tail. This is $o(p^2)$ here, since $q$ grows at least as a positive power of $C$. Discarding bad outcomes loses at most $o(p^2)f$ in expectation. Some good outcome therefore keeps at least $p(1-2p)f$ edges. Dividing by $(1+p)pq$ gives a fractional matching, hence an integral matching of at least $(1-3p)f/q$ by bipartite flow integrality. The physical roles are now disjoint. At most one edge per label needs to be dropped to enforce $h$ starts. Since $ph=o(1)$ this proves the opening claim.

**Conditional version.** Clear a safe seed $P$ and all its external neighbours, and optionally further vertices, at total cost $k$. Keep the surviving labels as $I'$ and their original pools. Apply (1) with $m'=|I'|$ to get at least $(1-3p)(hm'-k)-m'$ routes after rounding when $hm'>k$. Every witness extends by the same $P$ in $G$, since the remainder avoids its neighbours. The pool points witness omissions from $S$ in the remainder, and could belong to $P$. To keep them outside the seed as well one may delete $P$ from the pools first when $|P|\le r/4$, using $q=\lfloor r/(4(h+1))\rfloor$ and the same restoration proof. For example $k=o(m)$ leaves $(1-o(1))hm$ direct routes.

## 5. Full starts inside one witness, repeated disjointly

Let $l=\lfloor g^{1/8}/20\rfloor$. Given **any** originally safe seed $P$ of size at most $l$ and a disjoint avoided set of at most $lC$ points, the same sample and ownership give $l$ safe sets $P\cup S_j$ outside the avoidance with the following properties. Write $A_j=I\cap S_j$, $d_j=C-|S_j|$.

* $|P|\le d_j<|A_j|\le a$.
* All but at most $2|A_j|/(h+2)$ labels in $A_j$ can simultaneously start $h$ direct routes in that very $S_j$. Each projection system may be chosen after seeing the selection.
* The sets consisting of $S_j$ and its used contacts are pairwise disjoint and avoid the seed and the prescribed avoidance. Terminals belong to $S_j-A_j$.

To prove this, clear the seed, its neighbours, the avoided set and all earlier selections and used contacts. The initial bill at this step is at most $l(C+1)+lC+2lC$ since the routes use distinct terminals in their own selection. Also clear any surviving label whose pool has lost more than $r/4$ points. This costs at most four times the initial bill divided by $r$ by disjointness, and clearing labels does not affect the pools. The total $k$ is less than $m/2$. More than $k$ labels survive. By [conditional copying](ConditionalCopies.md#1-a-common-price-for-exclusion) at unit demand, some intrinsic selection $S_j$ of the remainder has $|A_j|>d_j$. It can be extended to a maximal one. The seed returns by construction.

Run the network on **only this selection**, with labels $A_j$, source capacities $2h+1$, point and terminal capacities one and the same arbitrary mixed projections (using undeleted omitted points). Each list has at least $3r/4$ points before cutting. Section 3 still applies to restorations of size $(2h+1)|B|$ after losing $2h+1$ more points per list, since the estimates have a vanishing ratio.

For a minimum cut let $B$ be the surviving source-side labels after discarding those paying at least $2h+1$ point arcs. The restoration giving (2) now implies
$$
        |Z|\ge (2h+1)|B|-|A_j|-d_j .
$$
Thus the flow is at least $(2h+1)|A_j|-|A_j|-d_j$. The total number of unused starts is less than $2|A_j|$. Each label getting fewer than $h$ units wastes at least $h+2$. Truncate the successful labels to $h$ routes each. No rounding loss occurs, since points outside $S_j$ and terminals inside it are already separated. This proves all three assertions inductively.

This proves a large simultaneous routing requirement at Ramsey order. It does not show a cut below the threshold in (1). When testing only traditional capacities $h$ at labels, the possible loss of one per label also remains. The new point is that neither a common safe base for the pools nor intermediate labels are needed for the quantitative recovery test.

[Checks](moving_bases.py) exercise moving restorations, cut outputs and the separation of physical roles.
