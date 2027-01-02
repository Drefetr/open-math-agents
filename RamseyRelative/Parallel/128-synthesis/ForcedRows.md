# Least triangle support with unrestricted changes to root rows

[ActiveContacts](ActiveContacts.md) found least rows assuming retained marked spokes stay marked. We remove that assumption. There is a **least set of surviving triangles**, even though the optimal rows need not be unique. The same polynomial procedure simultaneously finds every possible unconditional return and every possible two-site replacement. It needs no private graphs as in [PrioritySites](PrioritySites.md).

## 1. What is optimized

Take a four-clique-free graph $G$ of safe rank $C$. Safety forbids triangles and bare edges (edges without a common neighbour). Fix independent roots $I$, any deletion $Y$ outside them and $W=V(G)-(I\cup Y)$. Keep $G[W]$ unchanged. Each root may be reserved (no site), represented once, or represented by two adjacent sites. Allow arbitrary rows into $W$ and arbitrary contacts between sites of different roots.

Require every output-safe selection to project injectively to an originally safe selection after adjoining **all** reserved roots. This is a local requirement on all selections, stronger than preserving just the cap. The edge of a double must be bare, since otherwise its two ends are safe. More than two sites for one root are impossible under injectivity since every pair would have to be bare. The output is required to be four-clique-free.

Write $L_i=G[N_G(i)\cap W]$ and let $B_i$ consist of the original bare neighbours there. These are isolated in $L_i$. We may discard all contacts not projecting to old edges. Indeed for each original forbidden clique the corresponding preimage after removing reserved roots must be unsafe for every choice of representative. For a triangle with one represented root the certificate is a surviving triangle or a bare side, all projecting to old edges. For an original bare spoke the corresponding contact must be bare. A reserved root requires $B_i=\varnothing$ and every edge of $L_i$ bare in the output. Original exterior forbidden cliques have their own certificates entirely in $W$. Removing the extra contacts preserves all those certificates and the bare edges within doubles. This removes all contacts between distinct root labels by independence. Henceforth use only old neighbours.

Call an exterior edge active when it has a tip in the output, including unselected sites. For an active edge $xy$ of $L_i$, every representative of $i$ must either see both ends or see one by a bare contact. Otherwise its selection with $x,y$ violates projection. Conversely these tests, the bare spokes and the reservation conditions suffice, since no forbidden clique contains two roots. In a double the rows are disjoint, so the ends of every active link edge must go to opposite rows by bare contacts. In particular a double with $B_i\ne\varnothing$ is impossible.

## 2. The local problem at a tentative active set $D$

In each link $L=L_i$ consider the graph of demanded edges $A=E(L)\cap D$. Only components with an edge matter. A single site can always retain the full link. For a nontrivial component there are two possibilities in any solution.

* Every vertex sees the site by a marked contact.
* One shore sees the site by bare contacts and the other is omitted.

Indeed a marked contact forces every demanded neighbour to be retained, hence marked. An omitted point forces all demanded neighbours bare, and a bare point forces **all link neighbours** omitted. This also explains why orienting the components independently could fail.

Test each possible bare vertex $x$ incident to $A$. Starting with $x$, close a set $P$ under
$$
             u\in P,\quad uv\in E(L),\quad vw\in A
                      \quad\Longrightarrow\quad w\in P.             \tag{1}
$$
Reject if $P$ contains a link edge. Every forced point must be bare in any realization with $x$ bare. If the test succeeds, make $P$ bare and omit its link neighbourhood. This orients whole demanded components wherever it touches them. Indeed neighbours of $P$ have all their demanded neighbours in $P$, and demanded neighbours of $P$ are omitted. The untouched components can retain every vertex. Omit all other points except $B_i$, retained bare throughout.

Call a nontrivial component forced if **no** starting point in it succeeds. Write $M_i(D)$ for the union of forced components' vertices. These, and only these, need marked contacts, simultaneously. To see this, list one successful closure for each other component. On each component touched by the list take its first orientation. If two adjacent bare points came from different choices, the earlier closure would already have touched the later point's component. Nor can a chosen bare point be adjacent to a forced component, for the same reason. Thus retaining precisely the forced vertices and the selected bare points together with $B_i$ works. The retained marked contacts really are marked, by their demanded partners.

The set $M_i(D)$ is monotone in $D$. A feasible single row for more demands works for fewer, with its bare and marked spokes unchanged since these depend only on its own row. Equivalently a successful closure for the larger demands touching an old forced component would orient it. Two-site solutions on demanded components also give a single-row orientation by taking one shore, so they cannot evade forced vertices.

## 3. Across all roots

Initialize $D$ with the edges in triangles of $G[W]$. Iterate to stability
$$
                 D\ \leftarrow\ D\cup
                        \bigcup_{i\in I} E(L_i[M_i(D)]).            \tag{2}
$$
Write $D_*$ for the result. Every step is mandatory in every admissible output. Initially this holds because the exterior is fixed. If the demands so far are mandatory, all forced vertices at each root must see its unique site, hence all edges among them acquire a tip. This proves the induction, including the impossibility of reserving such a root or doubling it.

At stability install the simultaneous single rows of §2. The only supported exterior edges are exactly $D_*$, because bare points have no retained neighbours in their links. All active demands are covered. Thus the construction realizes exactly the mandatory triangles (identifying a single site with its root). It also minimizes marked edges by inclusion in the one-site model. Tests (1) and (2) use only reachability and edge scans with at most $|E(G[W])|$ strict global rounds.

Now use the following simultaneous upgrades with $A_i=E(L_i)\cap D_*$.

* Reserve every root with $B_i=\varnothing$ and $A_i=\varnothing$.
* Double every other root with $B_i=\varnothing$ for which the graph **induced in $L_i$** on the endpoints of $A_i$ is bipartite. Use its shores as the two rows.

These roots have no forced contacts. The upgrades leave $D_*$ unchanged. The local tests in §1 prove projection and show that the two lists exhaust the possible reservations and remaining doubles, respectively. All installed triangles lie in the original graph, with no triangle touching a double, so the output is four-clique-free.

## 4. The Ramsey price and a global consequence

At the least failing cap let $n=|G|>M(C)$ with $M(t)$ the triangle-free Ramsey order at independence at most $t$. Write $e,b$ for the two list sizes. The output has order $n-|Y|-e+b$ and safe rank at most $C-e$. Thus when $e>0$,
$$
                 |Y|+e-b\ \ge\ n-M(C-e).                          \tag{3}
$$
This choice maximizes the excess over the smaller-cap bound in this model. Giving up a reservation gains at most two vertices and increases the Ramsey bound by at least two by disjoint union with an edge. With no reservations, maximum order forces $b\le |Y|$, strictly if equality loses a mark at minimum markedness.

In particular take $Y=\varnothing$ at minimum markedness. For **every independent opening** every originally marked spoke must be forced by (1)–(2), since the single rows alone keep order and never introduce marks. Thus every such spoke has a finite derivation from triangles entirely outside the pool. In particular if any root touches a mark, already at initialization at least one root has a forced component using only demands with exterior tips. A direct check on the last round alone would allow circular justifications. For any proposed stage, a forced component needs a failed closure from every possible bare start, each certified by two paths of (1) reaching adjacent points. All demands used in those paths must have earlier support.

## 5. Separation at arbitrary width

Use a root $p$ on a disjoint pentagon and square, adjacent to every rim point. Give each pentagon edge and three consecutive square edges a private exterior tip adjacent only to its ends. On the fourth square edge $ux$ put $q\ge1$ further independent roots, each seeing exactly $u,x$. Open all roots including $p$, with no preliminary deletion. This is four-clique-free since each link at a root is triangle-free and private tips have degree two.

The old closure retaining marked spokes restores all of $p$'s contacts, hence activates $ux$ and restores both contacts of every further root. Keeping $p$ unchanged also precludes reserving even one further root. Splitting $p$ by two bare rows is impossible because the demanded pentagon persists.

Here the pentagon is forced, while the square path can use alternate bare contacts. The last square edge stays bare, so **all $q$ further roots are reserved at once**. At cap $C-q$ the output costs just $q$ vertices. It could instead take a disjoint triangle-free graph of order $M(q)$ at the original cap. This is an unbounded distinction between the constructions on the same inputs, below extremal order. It does not show that an arbitrary first failure admits a profitable opening.

A second control explains why (2) needs iteration. Take a seven-cycle through $0,1$ at distance three, and a path $0,1,2,3,4,5$ with chords $04,15$, otherwise disjoint from the cycle. Give every cycle edge and every path edge except $01$ a private exterior tip. One root sees the cycle vertices, another the path vertices. The cycle forces the first root, activating $01$. Before that activation the second root can take $2,4$ bare and omit the rest. Afterwards the demanded path forces alternation in either bare orientation, with $04$ ruling out the even shore and $15$ the odd shore. Both chords become supported in the second round.

[Checks](forced_rows.py) compare the least support with the intersection over all single-row outputs on small controls, test simultaneous projections and exercise propagation between roots.
