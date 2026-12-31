# Assigning shared contacts in a Ramsey template

[TemplateCeiling](TemplateCeiling.md) removed a shared contact at both competing sites. We can assign one owner instead. At the relevant scale, a preliminary deletion costing $o(m)$ sites makes **every** ownership decision binary and independent of the other decisions at the same old vertex. The remaining constraints keep all actual triangle blockers.

The price of failure is either many disjoint high-mean witnesses, or repeated concentration of exponentially many **separated old traces at a single contested contact**. This is a statement about one installed template and one occurrence of the labels. It does not count different choices of a blocking edge in the same trace as different witnesses.

## 1. Cleaning the assignment

Use a four-clique-free remainder $R$ of order $n-k$ and safe rank at most $C-a$, $a\ge1$. Safe sets exclude triangles and edges without a triangle support. Use a triangle-free template $Q$ with $m$ sites, maximum degree $\Delta$ and independence number at most $b$. Each site $i$ starts with row $N_R(y_i)$ for a label $y_i$ from a region $V$ of size $N$. Repetitions are allowed. Let $P$ be the union of starting rows.

For each old $x$, take the subgraph of $Q$ induced by sites seeing $x$. Delete any site with degree at least two in any such subgraph. Each surviving subgraph is a matching and isolates. For uniform independent labels the expected number deleted is at most
$$
       m\binom{\Delta}{2}\sum_{x\in V(R)}
                  (|N_R(x)\cap V|/N)^3
       \ \le\ m\binom{\Delta}{2}|R|(C/N)^3.                       \tag{1}
$$
Indeed the centre and two distinct neighbours all need to see the same point. The degree bound in $R$ follows from neighbourhood safety.

Write $m'$ for the remaining site count, $p=m'-k>0$ for the surplus and $L$ for an upper bound on the number of surviving starting rows through any one point. At each old $x$ keep all isolate contacts. For every matching edge $ij$ at $x$ use one bit $(x,ij)$ choosing which of $i,j$ keeps $x$. The output has all surviving template edges. Their endpoints have disjoint final rows. All template edges are bare. Each row is triangle-free with its internal edges supported in $R$, so old bare edges remain bare and the output is four-clique-free.

In the maximum-order regime $n=L(C)$ with $k\le C(\log C)^A$, $N=\Omega(n)$, take $m=2(\lceil C(\log C)^A\rceil+1)$. For $\Delta=o(\sqrt C/\log C)$, (1) is $o(m)$ by the [Ramsey lower bound](https://arxiv.org/abs/1302.6279). Simultaneously one may take $L=O((\log C)^{A+1})$ for fixed $A\ge0$ by the binomial union bound of TemplateCeiling. Thus $p=\Omega(m)$. This works for the templates made from triangle-free extremizers there with $b=\Delta\lceil m/M(\Delta)\rceil$. One can also pay first for a prescribed region as in Section 5 there, recomputing the matchings on the surviving sites.

## 2. One formula for all old selections

Fix the cleaned instance. For each safe $U$ of $R$ with $a\le d=C-|U|<b$, call site $i$ open if $U$ can accompany it. The following tests are exact.

* A retained row point in $U$ that is isolated in the **final** row closes the site.
* A retained row edge with both ends in $U$ closes the site.
* Otherwise the site is open.

Indeed the first test detects a crossing bare edge, the second a triangle. An independent set of open sites can join $U$ simultaneously. Thus the exact condition for cap $C$ is that for every $U$ the open sites induce a graph of independence number at most $d$. In particular this condition and (1) do not by themselves imply a successful choice.

There is a monotone sufficient formula useful for identifying **opposite ownership demands**. Declare a site potentially open when every original blocker of $y_i$ in $U$ loses a contact. The blockers are old bare neighbours in $U$ and link edges with both ends in $U$. With no blockers it is automatically potentially open. A site open by the exact test is potentially open. The converse may fail when a formerly supported contact becomes isolated. A blocker must lose one of its contested points, since uncontested contacts remain. For every independent $(d+1)$-set of sites and each choice of a contested point to lose per blocker, forbid the simultaneous losses. If any blocker has no such point there is no clause for that set. Empty lists of losses give empty clauses. Each nonempty clause is a disjunction of literals demanding ownership by participating sites. Duplicate literals can be suppressed. Each variable occurs with at most one sign per clause by independence of the sites.

For fair independent bits let $q_i(U)$ denote the probability of potential openness and $\mu(U)=\sum_i q_i(U)$. This includes available labels at full cost one. If there are $s$ disjoint singleton blockers and $t$ disjoint pair blockers, all mutually disjoint, then $q_i\le 2^{-s}(3/4)^t$. One may instead use exact opening probabilities throughout the concentration bound below, but the signed clause argument uses potential openness.

**Realizability filter.** Throughout the rest of the argument retain a clause only if some complete assignment actually opens its entire specified independent set of sites with this very $U$, losing every contact named in the clause. Discard old selections that occur in no such excess. This filter is optional for the recovery test. It is valid because every exact excess yields a retained clause violated by its own assignment. In fact for a fixed independent set the site tests use disjoint bits, so the filter can be applied one site at a time. Do not condition the probabilities $q_i$ on realizability. The filter restricts the list to be covered, leaving the distribution unchanged.

## 3. A concentration bound independent of template degree

For fixed $U$, write $Z_i$ for the indicator of potential openness. For any subset $J$ of sites,
$$
         \mathbb E\prod_{i\in J} Z_i\le\prod_{i\in J}q_i(U).         \tag{2}
$$
Each independent bit occurs in at most two factors, with opposite monotonicities. Integrate it first, holding all other bits fixed. The average of a product of two oppositely monotone functions of one bit is at most the product of their averages, by expanding the two values. The averaged factors retain all remaining monotonicities. Iteration proves (2). For exact opening the monotonicities may fail. Instead each variable occurs in at most two factors, so the conditional Cauchy-Schwarz proof in TemplateCeiling gives the same exponential tail below with **half** the exponent.

Expanding the product of $1+(e^\lambda-1)Z_i$ for $\lambda>0$ and using (2) bounds its expectation by $\exp(\mu(e^\lambda-1))$. Thus for $\mu\le(1-\epsilon)(d+1)$, $0<\epsilon<1$,
$$
       \Pr(\sum Z_i\ge(1-\epsilon/2)(d+1))
                  \le\exp(-\epsilon^2(d+1)/8).                   \tag{3}
$$
Indeed the optimized exponent at threshold $t>\mu$ is $t\log(t/\mu)-t+\mu\ge(t-\mu)^2/(2t)$, with zero mean immediate. No template degree occurs in this bound.

Call $U$ expensive when $\mu(U)>(1-\epsilon)(d+1)$ and cheap otherwise. Cover the cheap traces $U\cap P$ separately at each depth by balls of symmetric-difference radius $\lfloor\epsilon(d+1)/(2L)\rfloor$ with cheap centres, taking $L\ge1$. Each changed point affects at most $L$ tests, for every orientation. A violated clause in a ball forces the centre event in (3). Consequently, after hitting the expensive selections by deleting $s<p$ old vertices, an order gain follows if
$$
              \sum_{a\le d<b} F_d e^{-\epsilon^2(d+1)/8}<1,        \tag{4}
$$
where $F_d$ are cover sizes for the remaining cheap selections. The physical deletion is performed **after** installation. A surviving excess was already safe in the larger graph and hence would violate a remaining clause.

## 4. A simultaneous obstruction at maximum order

Assume no order gain is possible. Either there are at least $\lceil p/2\rceil$ vertices required to hit all expensive old selections, or there are at least $\lceil p/6\rceil$ triples $(x,ij)$ disjoint in old point and in both sites with the following property. For each triple, at some one depth $d$ there are at least
$$
             \frac{\exp(\epsilon^2(d+1)/8)}{2bD_*}                \tag{5}
$$
cheap traces separated by more than $\lfloor\epsilon(d+1)/(2L)\rfloor$ on $P$, all containing $x$. Here $D_*$ is the total number of ownership bits. They have clauses asking for the **same** owner of $x$ across $ij$. There is also a clause demanding the opposite owner, possibly at another depth. If $D_*=0$ only the first alternative is possible.

The first alternative is a transversal bound. It implies a disjoint packing of size at least $\lceil p/(2C)\rceil$ for nonempty selections by a maximal packing.

**Proof.** Otherwise delete a transversal of size below $p/2$ from the old points, keeping the ownership variables defined on the original installation. Whenever fewer than $p$ total vertices have been paid, for every assignment an excess still survives. Trim to exactly $C+1$ points. The resulting clause uses only surviving selected sites and old points. This holds even if a lost contact was assigned to a now-deleted site. Thus the remaining cheap clauses, indexed by avoiding selections and avoiding independent site sets, are insoluble. There are no empty clauses since $d+1$ automatically potentially open sites would violate cheapness.

Take a minimal insoluble subfamily. Every occurring variable appears with both signs. Otherwise satisfy its one sign and use minimality on the other clauses. For every occurring variable, sign and depth take a maximal separated packing of its indexing traces at the stated radius. These packings together cover the core by balls. Each orientation violates a clause, so summing (3) over these centres gives at least one. There are at most $2bD_*$ classes, proving (5). A requested contact is part of an actual blocker, so $x\in U$ in every such record.

Charge the three vertices $x,i,j$ and repeat while the bill is below $p$. No later clause can use this point or select either endpoint, so the resulting triples are disjoint. At least $\lceil p/6\rceil$ iterations are possible. With the filter, each direction has a witness in an actual excess of the original cleaned installation for some assignment. These assignments can differ. The two signs need not both be indispensable for the exact opening test.

In the polynomial minimum-depth regime of TemplateCeiling, $a\ge C^\zeta$ with fixed $\zeta>0$, $b,D_*$ are polynomial and a fixed $\epsilon$ gives $\exp(\Omega(d))$ distinct traces per triple and distance $\Omega(d/L)$. These are traces of shallow safe old parts. Extending them to maximal selections can erase separation. The expensive alternative still requires control, particularly when many labels can enter individually.

## 5. A strict gain from assigning ownership

Take $s$ disjoint paths on three old vertices $x_i,y_i,z_i$ in that order. Let $C=2s+a$ with $1\le a<s$. Take a matching of $s$ site edges, labelling both ends of edge $i$ by $y_i$. There is no cleaning cost. Removing shared contacts from both rows gives rank $3s$, exceeding the cap. Give $x_i$ to one endpoint and $z_i$ to the other. Each module becomes a five-cycle, so rank is $2s$ and the gain is $2s$ sites. The fair random split succeeds exactly when at most $a$ modules give both contacts to one endpoint, since such a module has rank three. This control is below first-failure order.

[Checks](contact_ownership.py) compare actual conflicts and clauses and test the joint probability inequality. The general comparison remains open.
