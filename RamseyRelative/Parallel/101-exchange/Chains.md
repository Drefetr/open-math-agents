# Recolouring and simultaneous choices

Use the [report](README.md) notation. Sections 1–2 work for any nonempty family of intrinsic witnesses in $H$. If old bare pairs are erased as well, **recompute** the family and its intersection. Neither endpoint is assumed compulsory in that generality. The main report uses no bare erasures.

## 1. Exact decomposition

Put $K=\bigcap\mathcal W$. A far pair inside $K$ finishes immediately. Otherwise the following procedure captures every legal full hit.

1. Take any legal batch $F_0$ with both ends outside $K$. Filter out the sets hit, keeping the original $K$ for centres. Set $H'=H+F_0$.
2. For $t\notin K$ list the $k\in K$ far from $t$ **in $H'$**. Properly list-colour a domain $I\subseteq V\setminus K$ in $H'$. Add $t\,c(t)$ for $t\in I$. Each remaining witness is hit exactly when it meets $I$.

One new edge of step 2 cannot make a triangle by farness in $H'$. Two must share a centre and have adjacent targets since each target is used once. Properness excludes this. Three are impossible by bipartiteness. This handles mixed triangles, including those with two pairs of $F_0$. Conversely, split any legal hit into its pairs outside $K$ and remaining contacts. Multiple contacts at a target hit the same sets, so keep just one. Legality persists and forces both the lists and properness.

Thus one can add outside pairs and **rebuild** a tentative colouring against the updated lists. Another sufficient test partitions the family into groups with local intersections $K_i$. In any order, hit each remaining group using its own centres on the graph including all earlier insertions. [Example.md](Example.md) needs the extra freedom even with $K=\{x,y\}$.

## 2. Exact cost along recolouring chains

Fix the outside batch, possibly empty. Use only the remaining family and $H'$ here. Maximize the number hit by a list-coloured domain $I$, then minimize $|I|$. Each $s\in I$ has a different private witness meeting $I$ just in $s$.

Partition the colours into blocks of one or two. Use a dummy second colour listed nowhere for singletons. Let $I_b$ be the old targets in block $b$. Take **any** new domain $T$ disjoint from $I$ with a proposed proper list colouring of its own. Let $g$ count the old misses meeting $T$. Old targets can change colour within blocks or be removed.

On the disjoint union $J'$ of the graphs $H'[I_b]$ place requirements 0 (stay) or 1 (swap). The states mean retaining the old colour or taking the other colour of the block. For each state forbidden by the list or by a neighbour in $T$, require the opposite state. Both requirements may occur at one vertex, giving a path of zero edges. Edges between blocks cannot be monochromatic. Define

$$
 \lambda_T(D)=
 \#\{W: W\cap T=\varnothing,\quad \varnothing\ne W\cap I\subseteq D\}.
$$

**Chain lemma.** Deleting $D\subseteq I$ permits this recolouring exactly when $D$ meets every path between opposite requirements in $J'$. Every such separator satisfies

$$
 \lambda_T(D)\ge g+\mathbf 1_{\{|D|>|T|\}}. \tag{9}
$$

Each remaining component must take a single state since neighbours have opposite old colours. Conversely a component with consistent requirements can take that state, freely if unconstrained. The gain is $g$ and the exact loss is $\lambda_T(D)$. A smaller loss improves the first objective, or at equality a larger deletion improves the second. Deleting one vertex charges only its private witnesses avoiding $T$. In general the exact loss is the minimum load on $D$ over assignments of each old hit avoiding $T$ to one of its old targets. Assign outside $D$ whenever possible.

If $g>0$ there must be a path. Let $\ell$ be the least **number of vertices** on one. For $0\le i<\ell$, the layer $D_i$ at distance $i$ from the 0 requirements separates them from the 1 requirements. Every path starts in layer 0 and reaches distance at least $\ell-1$. The layers are disjoint, so no nonempty old trace can be charged twice. Thus

$$
 \#\{W:W\cap T=\varnothing,\ W\cap I\ne\varnothing\}
 \ge \ell g+\sum_{i=0}^{\ell-1}\mathbf 1_{\{|D_i|>|T|\}} .\tag{10}
$$

For example let a missed target $t$ admit colour $a$. Try $T=\{t\}$ in colour $a$, pairing $a$ with $b$. Each neighbour using $a$ must swap. At least one such neighbour must reach either a vertex without its alternate colour or a neighbour of $t$ using $b$, else all required swaps are free. The latter path closes an odd cycle through $t$. A compulsory tip can be the second colour. Each vertex on a simple chain has a distinct private witness. Some private witnesses can themselves contain $t$, so (9) excludes them from the loss.

When $K=\{x,y\}$ take one block. The cuts over all proposed $T$ give an **exact stopping criterion** for both objectives. Every new solution retains some subset of $I$ and colours further targets outside it, and the retained part differs on each remaining component by at most a swap. Starting even from a nonoptimal $I$, full coverage is equivalent to some $T$ hitting all old misses and some separator with $\lambda_T(D)=0$. For more colours (9) remains necessary. For completeness one may first prescribe any retained targets moving between blocks, remove them from the old domain and include them among the prescribed new targets before testing full coverage.

## 3. Many different exteriors

After the common batch of the report each relevant target in a surviving witness has just one possible colour. Use its graph $J$ from §2. For each genuine exterior $R$ in (2), put $B=J[P]$. The following test decides whether an independent $I$ hits all maxima of $B$.

Fix a maximum matching and use one slot per matched pair and one per unmatched point. Every maximum independent set omits exactly $d=|P|-\nu(B)-\alpha(B)$ slots. Group the maxima by the exact omitted slots and discard unrealized patterns. In one group the choices consist of fixed singletons and one bit per occupied matched pair. The only other restrictions are forbidden pairs coming from edges. Hence they are closed under coordinatewise majority of three. A forbidden pair in the majority would occur together in at least one of the three.

**Two-point lemma.** In any one group hit by $I$, some subset of $I\cap P$ of size at most two already hits the group. Take an inclusion-minimal hit. If it has three distinct members, choose for each of those three a maximum meeting the hit only there. Majority is another maximum in the group and avoids the hit, impossible.

For every group of every genuine fibre, list singleton and independent two-point hits. A full hit by the two rows exists **if and only if** one listed set can be chosen per group with independent union in $J$. Necessity uses the lemma on the same proposed $I$. Sufficiency installs the union. At $d=0$ there is a single group per fibre. In general at most $2\binom{|P|-\nu(B)}{d}$ points of a successful insertion suffice on this fibre.

As a uniform simultaneous subcase, suppose there are at most two choices per group after dropping supersets of singletons and none of the lists is empty. Use one bit per group (duplicate a sole option). When options $i,j$ of distinct groups conflict by adjacency across them, draw $i\to\bar j$ and $j\to\bar i$. Descent follows unless some option reaches its own opposite and conversely. Mutual reachability is impossible in a consistent choice. Otherwise order the strongly connected components topologically and select the later option of each complementary pair. Since every implication has its contrapositive, a selected option cannot imply a rejected one. This handles changing tips and available rows simultaneously.
