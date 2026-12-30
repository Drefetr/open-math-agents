# 125 · The 5,4,4 window and repeated neighbourhood traces

**Partial result, paper proof with a finite site check.** Write $M(r)=R(3,r+1)-1$, with $M(0)=0$. A top is a maximum independent set. Suppose $q\ge13$, $m=M(q)$ and
$$
 M(q-1)=m-5,\qquad M(q+1)=m+4,\qquad M(q+2)=m+8. \tag{1}
$$
Take **any one** triangle-free graph $J$ of order $m$ and independence number at most $q$. Then

* Every degree is at least seven. In particular no closed-neighbourhood deletion comes within two vertices of the tight order at $q-1$.
* For every vertex $z$, among the vertices outside $N[z]$, **each two- or three-element trace on $N(z)$ occurs at most once**. Equivalently for every fixed set $S$ of two or three vertices, the pairs with common neighbourhood exactly $S$ form a matching.
* These restrictions hold simultaneously with the endpoint tests in §4. The matching assertion needs just the failure of nine at $q$, without the preceding five.

The [follow-up on overlapping neighbourhoods](Overlap.md) forces an anchor through a second common neighbour for every triple with the same singleton trace. It also proves an antichain test after one endpoint hit.

The construction below pays nine even with arbitrarily many extra contacts on the third pair. I do not exclude (1) in full.

## 1. From the mixed host to (1)

Use the least failing safe cap $C$, order $M(C)+1$ and global minimum number of marked edges there. The host is finite, simple and $K_4$-free. Safe sets avoid triangles and edges lying in no triangle. Restriction can make more edges bare, so an ambient cap bounds the intrinsic one from above. Smaller-cap induction supplies order bounds only.

Assume the actual three disjoint edges in one link with minimum ambient rows of costs $10,9,9$ as in [MixedRows §§1–2](../../JointRepair/MixedRows.md). Prices alone do not produce this matching. Put $q=C-2$. Either nine returns two roots, leaving intrinsic cap at most $q$ on $M(C)-8$ vertices. Thus $\Delta_2(C)\le8$ and the two four-point lower bounds force both steps to equal four. The union of the nines has size 15 with one surviving crossing. The one-site test there gives $15\ge2+\Delta_3(C)$, so the lower bound 13 is attained. Subtraction gives $M(q)-M(q-1)=13-8=5$.

The host range uses [Bridge §1](../111-synthesis/Bridge.md), [LossNine](../111-synthesis/LossNine.md) and [Minority §5](../../JointRepair/Minority.md), excluding failure through twelve and these deletions at thirteen and fourteen. Hence $C\ge15$. The guarded transfer in [Guard §1](../../JointRepair/Guard.md) is a separate same-order mark decrease under its coverage hypotheses. No guard, signing or host label is imported into $J$. The free construction in §2 has no lower rank cutoff.

## 2. A replacement with an arbitrary number of rows

Let $J$ now be any triangle-free graph with $\alpha(J)\le q$. Suppose $1,2,3$ are independent and
$$
 N(1)\cap N(3)=N(2)\cap N(3)=S,\qquad |S|\in\{2,3\}.
$$
We construct a triangle-free graph of order $|J|+9$ and cap $q+2$.

All of $S$ see all three points. Put $D=N(1)\cap N(2)$, containing $S$. These are all the vertices seeing at least two of the three. If $|D|=2$, use [108, Endpoints §3, two shared contacts](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/Endpoints.md). Otherwise choose $a,u$ in $S$, and take $v$ to be the third member of $S$ if present, any other member of $D$ otherwise. Put $W=D-\{a,u,v\}$. Every member of $W$ misses 3. Use table **12** if $v$ misses 3 and **123** otherwise.

Retain the induced graph $F=J-(\{1,2,3\}\cup D)$. Write $R_i=N(i)\cap F$ for any deleted vertex $i$. Install the following sites with the indicated rows on $F$. Site labels are hexadecimal and distinct from old vertices.

~~~text
site   0 1 2 3 4 5 6 7 8 9 A B C D E F
row    1 1 1 2 2 2 3 3 A A A U u V v w

12     03 08 09 0C 0E 0F 14 18 1A 1D 26 29 2A 2B 2E 2F 36 3A
       3B 3D 49 4B 4C 4E 4F 58 5A 5C 5D 5E 5F 68 6C 79 7A 7B 7C 8B 9D
123    03 08 09 0B 0E 0F 14 18 1A 1D 1F 26 29 2A 2C 2E 2F 36
       3A 3C 3D 49 4B 4C 4E 58 5B 5C 5D 5E 5F 68 6B 78 7A 7C 7D 7E 9D AB
~~~

Digits in the row line mean $R_1,R_2,R_3$. Row A is $R_a$. Lowercase u,v mean the full $R_u,R_v$ and uppercase U,V mean the same rows **minus** $R_a$. Replace site F by one mutually independent copy for each $w\in W$, with that copy's own row $R_w$ and all the displayed site neighbours of F. For empty $W$ omit F. We removed $6+|W|$ vertices and inserted $15+|W|$.

Every row is independent. The digit rows are pairwise disjoint since we removed all shared contacts. A is disjoint from U,V by subtraction. A digit row is disjoint from any row of a neighbour of that digit by triangle freedom in $J$. These relations cover every site edge. The displayed graphs have no triangle, and copying the last site preserves this. Thus the construction is triangle-free.

For an independent selection keep its old part in $F$. Let $I$ be the selected sites with all last-site copies omitted and let $h$ count the selected copies. Let $p$ count distinct digit rows in $I$. Use brackets for occurrence of a row name in $I$ and set
$$
 b=[\mathrm A],\quad i=[\mathrm u\text{ or }(\mathrm A\text{ and }\mathrm U)],\quad
 j=[\mathrm v\text{ or }(\mathrm A\text{ and }\mathrm V)],\quad
 z=\max\{b+i+j, [3]+j[\text{table 12}]\}.
$$
The old part can restore $p$ original digits. Alternatively it can restore $h+z$ points. Indeed all selected copies restore their originals, compatible with all of $a,u,v$ by independence of $D$. Each of the three indicators guarantees the entire original row was avoided. The other option restores 3 when its row occurs and also $v$ when permitted by the table and $j$. Both are compatible with the restored copies.

The exact finite inequalities are
$$
 |I|\le2+\max(p,z),\qquad
 |I|\le2+z\quad\text{if site F can be appended to }I.
$$
The second pays for **every** $h>0$ by adding $h$ to both sides. Hence the whole selection has size at most $q+2$.

[check.py](check.py) tests row disjointness permissions, all vertex triples and all $2^{16}$ masks of each displayed graph. Skip masks containing an edge. For masks without F check the first inequality. For masks containing F subtract one from the size and check the second. The output counts independent masks by size starting at zero. Run from the repository root with Python 3.10+.

~~~text
python -B RamseyRelative/Parallel/125-gains/check.py
12 [1, 16, 81, 170, 160, 66, 10]
123 [1, 16, 80, 163, 144, 53, 7]
~~~

This is a direct certificate. Exploratory SAT search supplied tables only. No search failure or tested conjecture is used. There is no new Lean development.

## 3. Consequences on one extremizer

For two vertices $1,2$ with the same trace $S$ of size two or three on $N(3)$, the three vertices are independent since $1,2$ share a neighbour. Section 2 contradicts (1). This also proves the matching formulation by taking 3 to be a repeated endpoint. In particular in any $P=N(a)\cap N(b)$ the pairs of codegree two form a matching, and for each fixed third witness $u$ the pairs with common neighbourhood exactly $\{a,b,u\}$ form another matching. No domination of $P$ by $u$ is needed. For instance a two-edge path of codegree-two pairs is now forbidden regardless of the codegree between its ends. The earlier shared-contact count alone allowed arbitrarily many extra contacts there.

By [108 §3](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/README.md) this same $J$ has diameter two, every edge is critical and every nonedge occurs in a top. At any vertex $d$ of degree $k$, put $F_d=J-N[d]$. Then
$$
 |F_d|=M(q-1)-(k-4),\qquad \alpha(F_d)=q-1.
$$
The cap follows by restoring $d$, and criticality on an incident edge supplies equality. In particular $k\ge4$ and degree four would give an actual extremizer one rank down.

Count the traces on $N(d)$ in $F_d$. None is empty. For each singleton trace its fibre is independent and can take the other $k-1$ neighbours, so there are at most $k(q-k+1)$ singleton points. Total incidences are at most $k(q-1)$ by independence of neighbourhoods. Thus
$$
 m\le 1+k+\tfrac12 k(2q-k)=1+kq-k(k-2)/2.
$$
For $4\le k\le6$ this is at most $6q-11$.

Here $m\ge6q-10$. For clarity use only [111, Domains](../111-synthesis/Domains.md) and the ordinary merge and one-rank gain of four in [Bridge §2](../111-synthesis/Bridge.md). At $q+2=15$ use 81. Write any larger $q+2=16+12t+p$, $0\le p<12$. Each merge with rank twelve adds at least $60+13=73$. Starting from 91 at sixteen, the remaining increment for $p=0,\ldots,11$ is at least
$$
 0,4,8,12,18,24,28,35,44,49,56,64
$$
by $M(p)+p+1$ for positive $p$. Use $2,5,8,13$ through rank four (edge, pentagon, eight-cycle with antipodes, thirteen-cycle with differences $\pm1,\pm5$), two successive gains of four for ranks five and six, then 108 §1 and Domains. For the thirteen-cycle construction a sum of two allowed differences is never allowed. Five independent points would have five cyclic gaps at least two summing to thirteen, with no gap or consecutive gap sum equal to five. The gaps must be a five and four twos, a four and a three and three twos, or three threes and two twos. All fail. Each entry is at least $6p-9$. Subtracting eight gives the claim. No prepared input is used. Hence $k\ge7$ and $|F_d|\le M(q-1)-3$.

## 4. Endpoint hits and the first obstruction

For each oriented edge $cd$ in this very graph use $L=N(c)-d$, $B=N(d)-c$, $T=F_d-L$. The $d$ family is the independent $(q-1)$-sets of $F_d$, the $c$ family those of $F_c$. The anchors are their intersection. For any independent $H\subseteq T$ hitting the $d$ family, adjoining one point on $H$ to $F_d$ gives cap $q-1$ at order $M(q-1)-(k-5)$. This still leaves at least two places. By 108 §5 and Endpoints §1 the opposite family has no independent hit in $T$ disjoint from $H$, and $K=T-H$ is square-free. These implications require an actual hit.

Here is a simultaneous count on that $K$. Fix $x\in K$, $Y=N_K(x)$ and, for each nonempty $B'\subseteq V(J)-K$ of size at most two, let $Y_{B'}$ consist of the members of $Y$ adjacent to all of $B'$. Among pairs in $Y$, let $e_i$ count those with exactly $i$ common neighbours other than $x$. All such neighbours are outside $K$ by square freedom. For $i=1,2$,
$$
 e_i\le \sum_{|B'|=i}\lfloor |Y_{B'}|/2\rfloor .
$$
Indeed each exact class is a matching by §3 with $S=\{x\}\cup B'$. Also $e_0\le (|Y|-1)_+$ by the unique-common-neighbour star forest in 108 §1. Thus the same exterior must pay at least
$$
 \sum_{w\notin K}\binom{|Y_{\{w\}}|}{2}
 \ge 3\binom{|Y|}{2}-3(|Y|-1)_+-2e_1-e_2
$$
by counting pairs with multiplicity. This keeps the individual witness sets, even when the hit varies.

The first obstruction is that the trace restrictions do not force a paying endpoint hit or a repeated small trace. In particular a full degree at $c$ gives the entire $L$ as a member of the $d$ family disjoint from $T$. Nor does the exact order one rank down supply a prepared graph on the labels of a deletion. The global exclusion of (1), and hence this route to excluding the actual mixed host, remains open.

## Provenance

Source branch **research/rr-joint-repair** refreshed at **6c673c32fa0c636a110600bbd9a2e112e86d5bea**, also the worktree base. The prepublication refresh still showed this pin. Older inputs follow [Sources.json](../111-synthesis/Sources.json), 108 at **b21e31e471d1c687c4cdd3a1b88537fe13abcd0d** and [107, Reuse](https://github.com/Drefetr/open-math-agents/blob/b5aa8ef152de1347b0387403227c4d233e8f4421/RamseyRelative/Parallel/107-balanced/Reuse.md) at **b5aa8ef152de1347b0387403227c4d233e8f4421**. The latter's two-input exposure and refill are not assumed for arbitrary rank maxima.
