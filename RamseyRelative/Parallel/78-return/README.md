# 78 · Returning a safe set in a spanning marked component

**The unrestricted comparison remains open.** There are two new tests that apply even with one spanning marked component. The first uses a minimal unsignable witness and no edge optimisation. The second uses only minimum marked count and localises where a large two-vertex cost must occur.

## 1. Order conclusions

Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(r)=M(r)-M(r-j)$ and $\Delta=\Delta_1(C)$. A marked edge has a triangle, a thick edge has at least two, a weak edge has exactly one and a bare edge has none. A safe set contains no bare edge or triangle. Use ambient markings for the rank $\rho(A)$ on a domain $A$. All graphs are finite, simple and $K_4$-free. A signing must split each triangle.

Assume comparison at caps below $C$. At a failure restrict to $M(C)+1$ vertices. An intrinsically safe set of an induced graph is ambient safe because its witnesses to marking persist. Consequently this restriction is valid and $\rho(G)=C$. A good signing gives comparison by keeping one sign and all bare edges. Thus a failure is unsignable. Use $C\ge11$ by [77 §1](../77-synthesis/Bridge.md). We use induction for order only.

**Theorem A.** If $G[A]$ is unsignable and $\rho(A)\le r\le C$, each row of the table gives a safe set of size $j$ in $A$ with total loss at most $L_j$. Every ambient-safe set on the corresponding remainder in $A$ admits the whole return. In particular
$$
 |A|\le M(r-j)+L_j,\qquad
 M(r)-|A|\ge\Delta_j(r)-L_j.
$$

| $j$ | $L_j$ in general | $L_j$ if all marked host edges have multiplicity at least three and $A=V(G)$ |
|---:|---:|---:|
| 2 | $2r-8$ | $2r-8$ |
| 3 | $3r-12$ | $3r-13$ |
| 4 | $4r-16$ | $4r-18$ |

In particular the general comparison follows at the first candidate cap whenever **any one** of $\Delta_2(C)\ge2C-8$, $\Delta_3(C)\ge3C-12$, $\Delta_4(C)\ge4C-16$ holds. In a failure the inequalities reverse strictly. The last column also works if just the edges of the chosen witness have three tips each *inside* $A$. [Returns §§2–3](Returns.md) proves the bounds and gives finer tests depending on actual links and shared choices. These bounds can be used together with the one-point bound $M(r-1)+r-3$ of 77.

**Theorem B.** Now minimise the marked count at this order and cap, with **no secondary objective**. Write $L_x$ for the graph on the marked neighbours of $x$, $f_x=\alpha(L_x)$ and $k_x=d(x)-f_x$. Call a thick edge $xy$ expensive if
$$
                     k_x+k_y\ge \Delta_2(C)+1.
$$
Call $x$ quiet if no expensive edge is incident to $x$ or opposite $x$ in an all-thick triangle.

* No two quiet vertices share a thick edge. In particular **every nontrivial marked component contains an expensive edge**. Every marked vertex with no weak spoke is nonquiet.
* With no weak edges, every component of each nonempty link at $x$ gives a triangle through $x$ containing an expensive edge. Thus for a marked component of order $s$ with expensive edge set $B$ and multiplicities $m_e$,
  $$
  s\le\sum_{e\in B}(2+m_e)\le |B|(C+1-\lfloor\Delta_2(C)/2\rfloor).
  $$
* An unsignable domain in which **all thick edges** have $k_x+k_y\le\Delta_2(C)$ would require a minimal witness $Q$ with at least seven ambient tips per edge on average, $k_x\ge d_Q(x)$ on its support and some $f_x\ge6$. Thus the induced graph on $k_x\le\min(8,\lfloor\Delta_2(C)/2\rfloor)$ is signable. The domain conclusion needs no optimisation.

In particular comparison follows under smaller-cap induction if a proposed minimum-marked failure has even one thick edge whose two ends are quiet. The order statement uses the actual gap. A certified lower bound may replace it in a sufficient test, making fewer edges pass the upper cost threshold.

**Population bounds.** Put $T_b=\{x:k_x\le b\}$. Every vertex has $k_x\ge\Delta\ge4$ by returning it alone. In particular $T_4$ is empty unless $\Delta=4$, in which case it consists of zero-slack vertices. [Packing](Packing.md) proves

| Hypotheses | Necessary upper bound |
|---|---:|
| General, $C\ge11$ | $|T_4|\le 21+(14-C)_+$ |
| General, $C\ge32$ | $|T_5|\le49$ |
| All marked multiplicities at least three, minimum marks, $C\ge11$ | $|T_4|\le15$ |
| Same, $C\ge14$ | $|T_4|\le14$ |

In the last two rows $G[T_4]$ consists of isolated vertices and a matching, with at most one further component, a path on three or four vertices or a pentagon. This includes vertices of arbitrarily large total degree with small $d-f$. For every fixed $b$, the general argument bounds $|T_b|$ independently of all sufficiently large caps. It applies to small slack $k_x-\Delta\le a$ by taking $b=\Delta+a$ with the stated gap and room conditions.

## 2. Proof of Theorem B

For every $x$ fix any maximum independent set $I_x$ in $L_x$. Its **row** is $U_x=N[x]\setminus I_x$ of size $k_x+1$. Returning $x$ works off that row. Write $x\to y$ when $y\in I_x$. These arrows record omissions from rows.

For a marked edge $xy$, put $T=N(x)\cap N(y)$ and $n_i=|\{z\in T:z\text{ lies in exactly }i\text{ of }U_x,U_y\}|$. Erase the union of the two rows and the $n_0$ missed tips, counting the returned endpoints in the loss. This suffices since each remaining neighbourhood is independent with marked spokes and **all** two-point tips are gone. Thus
$$
 \Delta_2(C)+1\le |U_x\cup U_y|+n_0.
 \tag{1}
$$
The pair is safe. It lowers the intrinsic cap by two, giving (1) by the order of the original host. If both rows contain the other endpoint, this implies
$$
                n_0\ge n_2+1+\Delta_2(C)-k_x-k_y. \tag{2}
$$

Consider a thick edge within the threshold $k_x+k_y\le\Delta_2(C)$. If $x\to y$, every tip belongs to $U_x$ by independence. Hence $n_0=0$ and the intersection of the rows has size at most one by (1). The opposite arrow would put two tips in the intersection. Therefore $x\in U_y$, already accounting for the allowed intersection. **For every tip $z$ we have $y\to z$.** In an all-thick triangle with all three edges within threshold, one arrow therefore forces a directed three-cycle. Otherwise there are no arrows there.

At the minimum of the marked count there is no nonzero partial signing splitting every touched triangle. Erase all edges given one sign. Every touched triangle is destroyed and contains a retained edge made bare. Old bare edges persist, so no new safe set occurs and the marked count drops. In particular a triangle cannot have two weak sides, as those two could be given opposite signs. Every marked vertex has a thick spoke.

For each $x$ consider the link on its thick neighbours using only thick opposite edges. This link has no bipartite component, including an isolate. Otherwise sign those spokes by the shores. Any touched triangle outside the all-thick link can be completed by a weak side, used in that triangle alone. This is the local rigidity from [37 §4][37], independent of any bare-count choice.

If $x$ is quiet, give its outgoing thick spokes one sign, its incoming thick spokes the other. These are disjoint. The directed-cycle rule splits each touched all-thick triangle at $x$. Equivalently, signed spokes would comprise a union of bipartite components of this link. Thus there are none. **Every thick edge at a quiet point is in both endpoint rows.** If $xy$ joins two quiet points, each tip has a thick spoke to at least one end and so belongs to their union, contradicting (2). This proves the assertion even with weak edges. A marked vertex without weak spokes keeps some thick neighbour, so cannot be quiet.

If the component has no weak edges, $I_x$ meets every link component by maximality. Applying the same signing in just one component proves the stated refinement. Each expensive edge accounts for its endpoints and at most $m_e$ other points. The tips are independent by $K_4$-freeness, so $m_e\le\min(f_x,f_y)\le C-\max(k_x,k_y)$, giving the bound on $s$.

### The unsignable subdomain test

Take an edge-minimal unsignable $Q$ in the domain, with isolates discarded. Use the same rows of the ambient host. Every edge of $Q$ is thick in $Q$. Its triangles are connected by shared edges since otherwise their proper edge pieces could be signed separately. All its edges are within threshold by hypothesis. If one has an arrow, propagation makes every triangle a directed cycle. Sign an arrow by whether it increases in a fixed total order on the vertices. This splits every cycle, impossible. Consequently every $Q$-edge is covered at both ends, giving $k_x\ge h_x=d_Q(x)$.

For $xy\in E(Q)$ write $c_{xy}$ for the number of its tips in $Q$. These all count in $n_2$. By (2), each edge has at least $2c_{xy}+1$ ambient tips and at least $c_{xy}+1$ tips in $I_x\cap I_y$. The incidence rank argument in [Returns §2](Returns.md) gives average $c_{xy}\ge3$. For fixed $x$ every $z\in I_x$ sees at most $f_x$ members of $N_Q(x)$ because the common neighbours of $xz$ are independent. Thus
$$
 f_x^2\ge h_x+\sum_{y\in N_Q(x)}c_{xy},\qquad
 \sum_{x\in Q}f_x^2\ge4\sum_{x\in Q}h_x\ge32|V(Q)|+64.
$$
The last step uses the intrinsic excess from 77. It also gives some $h_x\ge9$. This proves the domain test. Only the order and the intrinsic witness inputs were used here.

## 3. Scope, replay and hand-off to 94

* [Returns](Returns.md) gives the exact $\Gamma$ criterion, simultaneous minimisation, proof of A and tests on neighbourhoods, common neighbours and unions of stars.
* [Packing](Packing.md) gives the growing-rank bound, its proof and the all-multiplicity-three-or-more analysis.
* [Checks](Checks.md) records the pins, commands and formalisation boundary. The Lean files prove the exact logical criterion, the ordered and pair returns, the local implication of B given the row, order and rigidity hypotheses, and the abstract packing inequality. The application to first failures, Theorem A and the numerical population conclusions are paper proofs. The finite controls are independent regression tests.

**First unresolved implication.** The arguments force expensive edges but do not exclude them. On a spanning component with high costs one still needs some safe $D$ with $|D|+\Gamma(D)\le\Delta_{|D|}(C)$, a different rank drop or another descent. No separator, signing deletion or consecutive five-point gain has been assumed.

**For 94.** Use the maximum of the one-point deficit, the three deficits in A and the small-rank deficits of 77 on an unsignable shore with budget $r<C$. For a spanning component track the expensive edges and the induced signable subset in B. In the no-weak case require the expensive-edge triangle cover in every link component, then apply the simultaneous witness-neighbourhood inequalities of [Returns §3](Returns.md) to those same labels. The low-cost population bounds constrain the original host only.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
