# Removing the tips of the requested pairs

In [SpreadRequests](SpreadRequests.md#3-coupling-the-requests-to-the-surviving-obstruction), the same owners lie on triangles of two kinds. Can triangles containing a whole requested pair and a point of another pair account for failure? **All such triangles can be eliminated simultaneously**, retaining polynomially many choices per owner. A surviving obstruction then has a subfamily in which every pair faces many disjoint original conflicts using just one of its ends.

## 1. Statement

Use the maximum-order, least-failing-cap hypotheses and notation of SpreadRequests. In particular $S$ is an exact original maximum of size $C$. Safety always forbids the bare edges and triangles of the original graph $G$. Write
$$
 f=\lfloor C^\alpha\rfloor,\quad t=\lfloor C^\beta\rfloor,\quad
 F=f^2,\quad L=100Ft,\quad g=2\alpha+\beta,\quad h=C^{1/2+\epsilon}.
$$
Take positive exponents satisfying
$$
 g<2\epsilon,\quad \max(2g,g+4\alpha)<a<1/2-3\epsilon,
 \qquad 3g+4\alpha<1/2+\epsilon .
$$
For instance every $g<1/9$ works by taking $\epsilon$ just above $g/2$ and $a$ just above $3g$. This is a sufficient range for this refinement.

From any prescribed positive-density region take the requests and the resulting $S$ of SpreadRequests. Either the [common comparison](PartialRows.md#3-when-a-maximum-spreads-out) succeeds on $S$, or the following hold together for sufficiently large $C$.

* There are at least $2F$ owners $i\in S$ on disjoint triangles $ij_i p_i$ of SpreadRequests, with $j_i\in S$ and the independent $p_i$ in the prescribed region outside $S$.
* For one $b$ outside $S$, each owner has between $r/2$ and $r$ pairs $xy$ completing $ixy$, where
$$
                 r=\Theta(C^{1/2+\epsilon-2g-4\alpha}).
$$
  All pairs are vertex-disjoint outside $S$, avoid all retained requests, and have $x\in N(b)$ and $y\notin N[b]$. In particular $r/L\to\infty$.
* In the graph induced by the pair endpoints every listed pair is bare. Between any two pairs the edges form a partial matching. Within this family **each pair** has one endpoint in $\Omega(r/L)$ original forbidden cliques with mutually disjoint sets of other pairs. Each clique uses distinct pairs, meets at least two owners, and uses at least one $y$.

The last lower bound grows polynomially. Section 3 also gives a density bound throughout the stated range. No newly bare pair is charged as a conflict.

## 2. Simultaneous removal of internal tips

Suppose the comparison fails. No originally safe set outside $S$ can contain $L$ disjoint blockers per owner for $F$ owners, even with overlaps between lists. Indeed the [restart proof](PartialRows.md#3-when-a-maximum-spreads-out) uses only joint safety. Protect all $F$ owners, avoid at most $4Ft$ earlier outside reservations per list, and take one start per remaining blocker. Against the base missing at most $F+2Ft$ points, any transversal costs at least the number of starts minus those missing points by the cap. This supplies $t$ disjoint mixed records per group, reserving whole blockers. Thin the triangle-free owner graph to $f$ independent owners and complete their first blockers to a common safe comparison outside $S$ of deficit $O(\sqrt{Cft\log C})$ as there.

Consequently **for every vertex** $v$, fewer than $F$ owners have $L$ disjoint pairs inside $N(v)-S$. Call these owners exceptional for $v$.

Use the lists *before* global disjointness in the last paragraph of SpreadRequests Section 3. Take $K=\Theta(C^{a-g})$ owners with the same $b$, each with $D=\Theta(h/C^g)$ disjoint split pairs, already avoiding the requests. Choose $8F$ owners uniformly. Conditional on retaining owner $i$, discard its pair if either endpoint has any other retained owner exceptional for it. The probability is at most
$$
                        2F(8F-1)/(K-1)=o(1).
$$
Thus some choice loses $o(FD)$ pairs overall. Keep $6F$ owners with at least half their lists. Greedily keep $d=\lfloor D/(40F)\rfloor$ pairs each, globally disjoint, since earlier choices spoil at most $12Fd$ candidates per list.

Draw an arc from a pair to another if an endpoint of the former tips the latter. There are no arcs within a list by four-clique-freeness. Each pair sends at most $12FL$ arcs by the exceptional-owner test. Sample pairs independently at rate $\rho=1/(1000FL)$. Write $\mu=d\rho$, which grows polynomially and satisfies $\mu/L\to\infty$. With probability tending to one every list gets at least $\mu/2$ samples by the binomial tail bound. Expected sampled arcs are at most
$$
                 6Fd\cdot12FL\rho^2=0.072F\mu.
$$
Simultaneously we may have fewer than $F\mu/4$ arcs by Markov. Remove one end per arc. At least $5F$ owners retain at least $r=\lfloor\mu/4\rfloor$ pairs. Trim to exactly these sizes.

Now no triangle among the endpoints uses a whole pair. This proves the partial matching assertion. A listed edge has its owner as original tip, so cannot itself be an original forbidden edge. Every original conflict here uses distinct pairs, crosses owners by safety of $N(i)$, and meets the $y$ side by safety of $N(b)$.

## 3. What must survive

On the remaining pairs form a hypergraph by projecting each actual forbidden clique to the two or three pairs it uses. Put $\lambda=100ft$, so $f\lambda=L$. Even $\lambda$ conflict-free pairs per owner on $F$ owners are impossible. First pick $f$ independent owners among them by triangle-freeness, then run the restart with only these $f$ groups, replacing $F,L$ by $f,\lambda$ throughout its reservation counts. The same argument works directly on any $f$ independent owners.

**Peeling.** The price of a pair is the fewest other pairs hitting every current conflict through it. Repeatedly remove any pair of price less than $r/(4L)$, recording a minimum cover at removal. Whenever an owner loses at least half its list, discard its remaining pairs as well, without recording those extra deletions.

If $F$ owners are discarded, choose $f$ independent ones and scan the recorded removals at just those owners in chronological order. Accept up to $\lambda$ per owner, skipping pairs vetoed by the covers of earlier acceptances. Fewer than $r/4$ pairs are vetoed in total. Thus all quotas fill since $r/L\to\infty$. The earliest accepted pair of any purported conflict would have vetoed a later member. This contradicts Section 2. Hence more than $4F$ owners survive, with every remaining price at least $r/(4L)$. A maximal disjoint collection of the other-pair sets through a pair covers them with at most two points per member. At least half its members use the same endpoint, giving the claimed bound, explicitly at least $r/(16L)$.

**Density on every restriction.** Take any $2F$ surviving owners and any $s$ remaining pairs per owner, $4\lambda\le s\le r/2$. Count original bare edges $E$ and original triangles $D_3$ on their endpoints. Then
$$
             \boxed{32\lambda E/s^2+128\lambda^2D_3/s^3\ \ge\ F.}
$$
Indeed sample at rate $4\lambda/s$. Every list receives at least $2\lambda$ samples with probability tending to one. If the inequality fails, expected surviving conflicts are below $F\lambda/2$, since each uses distinct pairs. With probability at least $1/2$ there are fewer than $F\lambda$ conflicts. Deleting one pair per conflict would leave at least $F$ owners with at least $\lambda$ pairs, impossible. This probabilistic proof applies separately to any fixed restriction of the same family. It needs no simultaneous good random sample.

## 4. A control with both triangle families

Modify the [split control](PartialRows.md#4-a-control-for-the-split-triangles) with $u$ owners and $w$ points on each side per owner. Keep the complete bipartite graph between all $X$ and all $Y$, the owner contacts to its own sides, and a private leaf on every side point. Add a private triangle $ij_i p_i$ at each owner. Take $S$ to be the owners, the $j_i$ and the leaves.

The only triangles are the private ones and $ixy$ on an owner's own sides, and there is no four-clique. The bare leaf edges and private triangles partition the vertices into pieces contributing at most one and two respectively. Hence $S$ is maximum at $C=2uw+2u$. The requests $p_i$ have disjoint anticomplete neighbourhoods across owners. Take $b\in Y_1$ and all owners except the first. Match each owner's sides bijectively. No listed edge has a tip in the endpoint graph, and all off-owner cross edges are originally bare. Each endpoint has disjoint singleton blockers in every other list. No two owners can simultaneously use even one such pair. The only exterior blockers of an owner against this $S$ are its own side pairs, those of a leaf are singletons, and $j_i$ has none. Thus for $t\ge2$ even alternative lists cannot give two groups on this maximum.

This persists with polynomial scales. Take $u=\lfloor w^{a/(1-a)}\rfloor$, so $u=\Theta(C^a)$ and $w=\Theta(C^{1-a})\gg h$. Each owner has price at least $w$. The control has order $4uw+3u<2C$ and fails a two-point leaf return immediately. It tests the simultaneous local obstruction only. In particular it does not supply the positive-density request selection argument at Ramsey order.

[Checks](clean_pairs.py) exercise the control, projection, replay and sampling identity. The unresolved step is to exclude this distributed interference at maximum order, or use it for a recovery. Even the common comparison alone would still need a proof of order gain. These are paper results.
