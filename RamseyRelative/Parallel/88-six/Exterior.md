# What the other constraints must do

Use [README §§1–2](README.md). We give tests uniform in $p$, including the one-double case. Throughout, extra crossing prohibitions may be present.

## 1. A common-host bound with both whole supports removed

Let $E_U,E_V$ be the exteriors after removing **every** part vertex on the indicated side. Write $f=6$ or $7$ for the number of removed $U$ vertices. Thus $|E_U|=m+3-f$ and $|E_V|=m-2$. Both have rank $p$, even intrinsically, since $\delta\ge5$. More precisely, deletion of up to $\delta+2-f$ further vertices in $E_U$, or $\delta-3$ in $E_V$, leaves order greater than $M(p-1)$. A $p$-set there cannot take even **one** removed label in ambient safety. In fact a safe $(p-j)$-set there cannot take any $j+1$ labels for $0\le j+1<k$, with $k$ as in README §2. This statement includes sets having no extension to a top.

For each ambient-safe $p$-set $A\subset E_U$, keep all prohibitions crossing from $A$ to $B=V\cup D$ whose whole $U$ part is in $A$. Their parts on $B$ must have transversal number at least **$p-1$**. For $A\subset E_V$ use $B=U\cup D$ and the bound is **$p-2$**. Indeed after deleting a transversal from $B$, every safe set left can take $A$. Its rank is at most $C-p=p+1$, allowing order at most $m+4$. Subtract this from $|B|$ in the two cases. The six listed constraints never contribute here.

Consequently comparison holds if the prohibitions between $E_U$ and $V\cup D$ have a vertex cover with at most $\delta+2-f$ vertices on the first side and at most $p-2$ on the second. On the reverse cut the corresponding allowances are $\delta-3$ and $p-3$. Choose $A$ avoiding the first portion of the cover by the deletion bound. The second portion is too small. These bounds use spare vertices on the opposite side, so checking only crossings in $U\cup V$ would be insufficient.

There is a joint version. Take any ambient-safe $A\subset E_U$ and $B\subset E_V$ of size $p$ each, with no crossing prohibition in $A\cup B$. On $D$ remove points individually forbidden by $A\cup B$. The surviving points must form a clique of order at most **three**. A nonadjacent pair could be added to reach $2p+2$ since no prohibition can contain both. For adjacent survivors the pair must be bare or have a common neighbour in $A\cup B$ to forbid that addition. In particular if the two exterior $p$-sets can be chosen compatibly leaving four individually available spare vertices, comparison holds. This is the same test in both seven-point forms of 65 §6, with $|E_U|=m-4$ in each.

## 2. External rows on the actual blocks

For a host-independent set $Y$, all contact requirements below refer to original host edges. Adding one site on an independent row makes only bare edges. For two adjacent sites with disjoint independent rows all new edges are again bare. In either case no old intrinsic marking changes and a safe selection takes at most one new site.

**On $V$.** Let $F$ be the six labels and $E=E_V$. Choose any independent triple $T\subset F$, any independent pair $P\subset F\setminus T$, and write $\{x\}=F\setminus(T\cup P)$. Such a pair always exists. For every independent $Y\subset E$ anticomplete to $P$ there is an intrinsic $(p+1)$-set of $V-x$ with trace **exactly $T$** avoiding $Y$.

Otherwise delete $x$ and install two adjacent sites on $T$ and $P\cup Y$. Every surviving top hits $T$, since only two other labels remain. A top missing $P$ must use $T$ and hence hit $Y$ under the contrary assumption. This gives order $m+5$ at cap $p+1$. In particular every permitted $Y$ can be avoided by a $(p-2)$-set of $E$ coexisting with the specified triple, with markings computed in $V-x$.

**On $U$.** For any choice of six representatives, take an independent triple $T$ and a nonadjacent pair $P$ of the complementary three. For every independent $Y\subset W$ anticomplete to $P$, an intrinsic top of $G[U]$ avoids $P\cup Y$. Otherwise attach the same two adjacent sites without a deletion. Every top hits $T$ and the other row would hit every intrinsic top. Again the order is $m+5$. Such an avoiding top must contain all four other representatives and their whole parts. This includes the alternate choice at a double.

**At cap $p$.** On either side fix any independent $P\subset F$ of size $k-1$. On $G[W\cup P]$ add one site with row $P\cup Y$, for any independent $Y\subset W$ anticomplete to $P$. Order $m+1$ forces an intrinsic $(p+1)$-set through the site. Its other $p$ points lie in $W$, avoid $Y$, and are intrinsically safe in $G[W\cup P]$. They cannot take any representative in ambient safety.

For example, fix a representative $x$ and such a $P$. Comparison follows if one can choose $Y$ as above containing every ambient bare contact of $x$ in $W$ and meeting every edge of the link of $x$ on $W$. The resulting $p$-set could take $x$. This includes the case of a bipartite link there with bare contacts missing $P$ and one shore in each nontrivial component anticomplete to $P$. Use those shores and the bare contacts.

## 3. Near-tops forced by erasing spokes

In any order-$m+1$ restriction of README §2 let $x$ be a compulsory label and $I$ a nonempty set of other compulsory labels adjacent to $x$. In its link $I$ is independent. Delete the spokes from $x$ to the open link-neighbourhood of $I$, making every $xI$ edge bare. There are no new triangles and no old bare edge is lost.

An intrinsically safe $(p+1)$-set still exists by order. It must contain $x$, since otherwise it would be an old ambient top omitting $x$. It misses $I$, so it is **not** an old ambient top. Its remaining $p$ points are ambient-safe and must contain the ends $u,v$ of a lost triangle $xuv$, at least one of them a neighbour of $I$ in the link. The edge $uv$ still has a witness $w\ne x$ in the modified restriction. Necessarily $w$ misses $x$ in the original graph by $K_4$-freeness.

When the compulsory labels consist of $x$ and its chosen neighbours $I$, all of $u,v,w$ therefore lie in the exterior $W$. This applies to each two-leaf star on $V$ and three-leaf star on the six $U$ representatives. The **same triangle** $uvw$ survives all complementary deletions for that choice of representatives. For six singletons it is entirely outside the list. With a double, an unused endpoint can occur in $W$, and the argument is made anew for the other choice. No arbitrary exchange between the resulting near-tops is used.
