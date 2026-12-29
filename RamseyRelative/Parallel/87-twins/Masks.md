# Which old contacts can one site represent?

Use the [notation of the report](README.md). This is a paper refinement of the forest theorem. The exact optimum is for a specified rule for returning labels. It does not bound arbitrary changes to the graph.

## 1. Choosing the permitted supports

Fix $Z\subseteq T$ and write $P=T-Z$. Keep $G[P]$. Choose a set $F$ of edges of $G[P]$ containing every edge in a triangle of $G[P]$ and contained in the set of ambient marked edges of $G$ on $P$. Let $r_F$ be the largest size of a triangle-free subset of $P$ with all its edges in $F$. Thus $r_F\le C-y$. This choice permits any subset of the old supports lost on removing $Z\cup X$ to be recovered.

Call $U\subseteq P$ allowable if $G[U]$ is triangle-free and $E(G[U])\subseteq F$. Write $I(U)$ for the isolates of $G[U]$. It **represents** $u\in X$ if both conditions hold.

* Every $t\in P$ with $ut$ bare in $G$ lies in $I(U)$.
* For each edge $ab\in F$ with $a,b\in R_u$, either $a,b\in U$ or $\{a,b\}\cap I(U)\ne\varnothing$.

The second test only needs the link edges in $F$. Testing just the triangles intrinsic to $P$ would omit edges supported by other new rows.

Take any number $m$ of independent sites with allowable rows $U_i$ into $P$. Let $W_i$ be any subset of the labels each represents. Put $s=C-j-r_F$ where $1\le j\le C-r_F$, and add $s$ independent twins complete only to the sites. Require

$$
     \left|\bigcup_{i\in I}W_i\right|\ge |I|+j
                       \quad\text{whenever }|I|>s.              \tag{3}
$$

**Conclusion.** The resulting graph is $K_4$-free with cap at most $C-j$.

Indeed no $K_4$ can use a twin or a site. The final marked edges on $P$ are exactly those supported internally or in at least one row. They are all in $F$. In a safe choice the part $Q$ on $P$ is therefore ambient-safe and has size at most $r_F$. A chosen site forbids every point of $I(U_i)$ by a bare edge and every edge in its row by a triangle. Hence each represented $u$ can be added to $Q$ in the old graph, including when the edge it would close into a triangle has regained its support. Independence of $X$ allows all those distinct returns simultaneously. Up to $s$ sites, or up to $s$ twins, fit by $|Q|\le r_F$. More sites exclude all twins and (3) pays. This proves the conclusion.

The order implication is

$$
 |G|\le M(C-j)+ |Z|+x+y-m-s.                                  \tag{4}
$$

In particular a reduction in $r_F$ can support **both** more twins and a larger threshold below which (3) is unnecessary. No claim that $F$ is the actual support set is needed. Conversely the exact final supports form a permissible choice if designing a whole family at once. The basic theorem uses $s=y-j$ for $j\le y$, without computing $r_F$.

## 2. The exact single-step test

Set $j=1$ and $s=C-1-r_F$. Let $X_F\subseteq X$ be the labels represented by at least one allowable row. On $X_F$ join $u,v$ if some **one** allowable row represents both. Write $a=|X_F|$, $c_F$ for the component count, and $d_F$ for the maximum number of components occupying at most $s$ vertices. Then the largest $m$ certified by (3) at this $F$ is

$$
 m_F=
 \begin{cases}
 s & a\le s,\\
 a-c_F+d_F & a>s .
 \end{cases}                                                    \tag{5}
$$

If $a\le s$ use empty rows with empty groups. More than $s$ indices would require more than $a$ labels. Otherwise the counting proof of [§2](README.md#2-more-than-one-twin-and-an-exact-count) applies verbatim with $y$ replaced by $s+1$. Every represented group lies in one component, every tree edge has an allowable row, and so does every required singleton. Crucially **all** the rows can be used together because they were tested against a common $F$.

Thus exclusion follows if for some $Z,F$,

$$
                 |Z|+x+y-m_F-s\le\Delta(C).                    \tag{6}
$$

One may use any proved lower bound for the right side. To optimize this test exactly one can enumerate $Z,F$ and the subsets of $P$ for individual rows, then take connected components. There is no need to enumerate resulting site families. Formulas (5)–(6) do not characterize the actual best cap after arbitrary rewiring.

## 3. Why some labels must disappear

Here take $Z=\varnothing$ and the original **minimum-marked** failure. Let $F_0$ be all ambient marked edges on $T$.

**Projection lemma.** If $X_F=X$, then $F=F_0$, and every allowable row representing $u$ contains all of $R_u$. Consequently for this mask the pair graph of §2 is exactly $L$.

Choose one representing row $U_u$ per $u$, independently. Keep $G[T]$, the same $X$ and $B$ and their rectangle. Shrink each old contact row to $R_u\cap U_u$. All old bare spokes remain. No triangle is created and every edge marked on $T$ in the result belongs to $F$. Every selected contact still forbids each of its old bare contacts. For a selected pair $ab$ in its old link with $ab$ still marked, the second test of §1 either gives a triangle through this contact in the shrunk graph or gives an isolated endpoint in $U_u$ that remains a bare neighbour there. Hence every safe set in the result was safe before. The old order and cap survive.

An omitted spoke would have been marked, contradicting minimality. Thus $R_u\subseteq U_u$, for every choice of the rows. Every old support from $X$ is then in $F$, so $F=F_0$. Any row representing two labels contains the literal union and passes the three tests on that union, by restriction. Conversely a passing union represents both labels when $F=F_0$.

**Localization.** For a proper mask, join labels of $X$ when both support the same edge of $F_0-F$. Every component with an edge must contain a label of $X-X_F$. Otherwise perform the projection just on that component. An edge outside $F$ supported by a changed label in the old graph had no intrinsic witness on $T$ and every other old supporting label belongs to the component. It has no support after the change. The proof above therefore still pays every affected link, while at least one marked spoke must be lost. Likewise, an isolated vertex of this auxiliary graph that solely supports a dropped edge must be ineligible.

This restriction is about the specified minimum host. It is not asserted after an intrinsic deletion. At $y=1$, $r_F=C-1$ and $a>0$, (6) at $Z=\varnothing$ asks for $(x-a)+c_F\le\Delta(C)-1$. Flexibility therefore has to compensate for the labels it loses.

## 4. Lean interface

[Twins87.lean](Twins87.lean) models a graph by a simple core relation $e$, a row relation $R$ indexed by independent contacts, and the twin count. The exact predicates `Free` and `Safe` list the possible four-cliques, triangles and unsupported pairs. No clique can contain two contacts. A twin has independent neighbours. A core edge has either a core witness or a contact witness, and a spoke can have only a core witness. Thus this gives the ordinary graph conditions on the disjoint parts. The lists of selected core vertices and contacts must be repetition-free. The number of selected twins can be positive only with no selected contact.

The reusable statement is `Twins87.compressAt`. For an old cap $C$, new rows satisfying `Rows`, every safe new trace having core size at most $C-s-j$, and every list of more than $s$ distinct sites representing at least its length plus $j$ distinct old labels, it gives `Free` and cap $C-j$ with $s$ twins. `Represents` uses the actual final supports. `compress` derives the pure bound for $s=y-j$. `forestCap` uses distinct child labels and increasing depth along every oriented edge. `whole` handles a whole old row whose bare contacts remain isolated. `projectCap` verifies that the projection preserves the cap. `loss` is the scalar order calculation for $s=y-j$ with the smaller-cap bound as a hypothesis.

The translation from a graph partition to this encoding, choosing $Z,F$, optimizing (5), the order induction, strict marked-count comparison and equality arguments are on paper. No import into an earlier proof stream is required.

## 5. Dropping all $y$ ranks and counting compatible tuples

There is another exact optimization when $j=y$ and we install **zero** twins. It works at every $F$, whether or not $r_F$ has fallen. Call $W\subseteq X$ admissible if $|W|\ge y+1$ and some one allowable row represents all of $W$. In this paragraph require every nonempty selection of indices to cover at least its size plus $y$ distinct labels. Repeated groups are allowed, with separate indices.

**The maximum number of sites is**
$$
 \min_{\mathcal V} \ \sum_{V\in\mathcal V} (|V|-y),              \tag{8}
$$
where $V\subseteq X$, $|V|\ge y+1$, and every admissible group is contained in some $V$. The $V$ need not themselves be admissible. The empty family works when there are no groups. A minimizing family exists with $|V\cap V'|<y$ for distinct blocks.

For the upper bound assign each site to a covering block. The expansion rule bounds the number assigned to a block by $|V|-y$. To attain equality, keep adding any admissible group preserving the rule until no addition is possible. Termination follows from the rule on all sites. Let $U(J)$ denote the union for a nonempty index set $J$, and call $J$ tight if $|U(J)|=|J|+y$.

Every admissible group $W$ lies in $U(J)$ for some tight $J$. Indeed insertion cannot fail on its own. A violation with previous indices $J$ means $|U(J)\cup W|\le |J|+y$, proving the assertion. Two tight sets $J,K$ have tight union if they share an index, since $|U(J)\cap U(K)|\ge |J\cap K|+y$ in that case. The same addition of sizes works for disjoint indices if $|U(J)\cap U(K)|\ge y$. Hence maximal tight sets are disjoint in indices and their label unions overlap in fewer than $y$ points. These unions cover all admissible groups. They account for every index too, because an installed group contained in a tight union cannot have its index outside the tight set. Their sum in (8) equals the number installed. This proves optimality without a search assumption.

**First-failure consequence.** For $Z=\varnothing$ put
$$
 h=M(C-y)-|T|=x+y-1-\Delta_y(C).
$$
For any *one* support mask, the admissible $(y+1)$-sets are confined to blocks as above with total $\sum_V (|V|-y)\le h$. Otherwise the cap-$(C-y)$ construction exceeds $M(C-y)$. Thus their count is at most

$$
                    \binom{h+y}{y+1}.                            \tag{9}
$$

Indeed $f(k)=\binom{k+y}{y+1}$ starts at zero and has nondecreasing successive differences, so $\sum f(k_i)\le f(\sum k_i)$. In particular at $h=0$ even one such row at **any** permissible mask excludes the case. At $h=1$ there can be at most one such tuple per mask. With $Z$ discarded use $h+|Z|$ instead. The same bounds hold for literal unions, using $F_0$. For $y=1$ this gives at most $\binom{x-\Delta(C)+1}{2}$ edges of $L$.

At equality in the site count $m=h$ with $Z=\varnothing$, each installed site must belong to some cap-$(C-y)$ top by the copying argument in [§1](README.md#1-dropping-one-rank). Its selected indices must be tight. Their union is the entire set of old contacts compatible with the core part of that top. An extra compatible label would fit simultaneously and violate the old cap. All claims of this section are paper proofs.
