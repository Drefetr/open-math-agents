# How many pins have to move?

There is an exact universal width parameter for guarding separated links. It also gives the **minimum number of original pin contacts that must be withdrawn** on the family of [CollectiveGuards §4](CollectiveGuards.md#4-a-sharp-family-including-guards-outside-the-links). This minimum permits arbitrary changes of the other bare contacts. In particular the bank assignments need not stay fixed or even be injective. Below the logarithmic threshold almost every root has to move a pin, yet one per changed root suffices. With unrestricted release the same exterior gives a superlinear gain.

Section 2 combines the width with a Ramsey construction on the released labels in one first-failure test. All traces are evaluated with one common set of triangle supports.

## 1. A parameter on a single graph

Fix a finite triangle-free graph $L$ with an edge and an integer $h\ge1$. A table of width $t$ has a triangle-free graph $Q$ on $[t]$ and entries $D_{ij}\subseteq V(L)$, each independent. In each column, adjacent rows of $Q$ have disjoint entries. For every independent $J$ of $Q$ require
$$
 \#\left\{j\in J:\ \bigcup_{i\in J}D_{ij}
                \text{ misses both ends of some edge of }L\right\}\le h.       \tag{1}
$$
Call such columns missed. Equivalently test only sets of size $h+1$, since a missed column stays missed on restriction whenever retained. Width also passes to restrictions. Let $w_L(h)$ be the supremum of feasible widths, allowing infinity. Put $M(h)=R(3,h+1)-1$.

* Always $w_L(h)\ge M(h)$ by empty entries on a Ramsey graph.
* If $\chi(L)\ge h+3$ then **$w_L(h)=M(h)$**. In any independent $(h+1)$-set of rows the union in each column is $(h+1)$-colourable. Its complement cannot be independent, so every column is missed. Hence $Q$ has independence at most $h$. At $h=1$ this gives the exact threshold for $\chi(L)\ge4$, and for $\chi(L)\le3$ use colour one on the diagonal and colour two elsewhere to get infinite width.
* For $\chi(L)\le4$ and $h\ge2$ the width is infinite. Use no template edges. In column $j$ give earlier rows colour one, later rows colour two and row $j$ colour three. In any triple the middle column cannot be missed.
* For every fixed $\chi(L)\ge5$,
$$
                             w_L(h)=\exp(\Theta_L(h))                        \tag{2}
$$
as $h$ grows. More precisely, with $q=\chi(L)$, every $t$ with
$$
                 \binom{t}{h+1}\left[\binom q2(1-2/q)^{h+1}\right]^{h+1}<1
$$
works. Choose an independent uniform colour class per entry with empty $Q$. For a fixed $(h+1)$-set, each missed column has omitted two colours, and the columns are independent. The union bound proves the assertion and gives exponential width, for instance $t=\lfloor(1-2/q)^{-h/2}\rfloor$ for large $h$.

For the upper bound take $\lfloor\sqrt t\rfloor$ independent rows of $Q$ by a neighbourhood or greedy selection. Colour each ordered-by-index pair $i<j$ among them by $(D_{ij},D_{ji})$, using at most $r=2^{2|L|}$ colours. If $\lfloor\sqrt t\rfloor\ge(2r)^{rh+1}$, successively retain a largest single-colour neighbourhood after choosing each point. At least a $1/(2r)$ fraction survives each step while at least two points remain. Among the first $rh+1$ points there are $h+1$ with the same outgoing colour. On those rows every participating column sees at most three independent sets counting the diagonal. They miss some edge or their union together with its independent complement would four-colour $L$. This contradicts (1).

## 2. Paying for released labels and guarding the others

Let $G$ be four-clique-free of safe rank $C$. Safety excludes bare edges and triangles. Open an independent pool of $t+p$ roots, leaving exterior $W$. Release $p$ roots completely. Keep rows $R_i$ into $W$ for the other $t$ roots, retaining their original bare contacts, with only original triangles in the resulting graph. Assume at least one mark is lost, counting also edges lost by releasing roots.

Use exterior selections $S$ safe with **these** supports. Let $O(S)$ be the originally returnable roots among the $t$ and $X(S)$ the passing roots among the $t$ outside $O(S)$. Passing means that adjoining this one root is safe with the installed rows. Every gainer in $X(S)$ has an original blocking pair in $S$.

Reserve $a$ disjoint groups $P_1,\ldots,P_a$ with independent union in $G[W]$. Let $u(S)$ count groups missed by $S$. Empty groups are allowed. Put
$$
             b(S)=C-|S|-|O(S)|-u(S).
$$
Suppose $b(S)\ge0$ everywhere and $b(S)\ge h$ whenever $|X(S)|>b(S)$. Use no groups when $a=0$, with $M(0)=0$.

For each root $j$ take a set $V_j$ of original neighbours containing both endpoints of some blocking pair in each such dangerous $S$ where $j$ gains. Suppose $G[V_j]$ maps homomorphically to $L$ by $f_j$. For a width-$t$ table install the contacts
$$
                        R'_i=R_i\cup\bigcup_j f_j^{-1}(D_{ij}).
$$
Require the added points outside $R_i$ independent and anticomplete to $R_i$, and $R'_i,R'_{i'}$ disjoint for $ii'\in Q$. Require any preimage point already in its receiving row to be isolated there. In particular this works automatically if the $V_j$ are pairwise disjoint and mutually anticomplete, disjoint and anticomplete to every row, and the old rows are pairwise disjoint.

**Claim.** We can attain order $|G|-p+M(a)-a$ at cap $C$ with strictly fewer marks. Hence in a minimum-marked maximum-order first failure necessarily
$$
                             p>M(a)-a .                                    \tag{3}
$$
This obstruction holds for every choice meeting the hypotheses, in particular for $t\le w_L(h)$ under the automatic compatibility conditions.

Install $Q$ and the enlarged rows. Independently use [Ramsey anchors](CoverAnchors.md) on the other sites. In a triangle-free extremizer of order $M(a)$ choose $a$ independent anchors, possible since otherwise one could add an isolate. Install its nonanchors with their induced edges. Attach each to precisely the groups indexed by its anchor neighbours. No edges join the two site systems. All added contacts and template edges are bare by the row conditions, independence of the group union, disjointness of groups and triangle-freeness of the templates. In particular the two systems can reuse physical points. The support on $W$ stays fixed.

In a safe selection over $S$, the chosen nonanchors can be extended in the extremizer by all anchors whose groups meet $S$, so there are at most $u(S)$ of them. At most $|O(S)|$ old answers occur. If there is an excess, the selected gainers $J$ number more than $b(S)\ge h$ on a dangerous trace. For each $j\in J$ the blocking pair maps to an edge of $L$ missed by all its selected rows. Indeed each nominated preimage point in an entry is a bare contact if newly added. Points already present were required to be isolated there. Now (1) fails, proving the claim.

The two tests must use the same exterior selection. In particular $b(S)$ can be negative even when the old installation passed the genuine-maximum test. At the least $a$ with $M(a)-a\ge p$, failure of the construction under automatic compatibility and sufficient width forces an actual trace with $b(S)<0$ or $b(S)<h$ and $|X(S)|>b(S)$. In either case
$$
                   C-|S|-|O(S)|<a+h .
$$
The original answers return simultaneously. Thus this is an original near-maximum, with the specific missed groups and any required blocking pairs coexisting. There is a smaller-cap version using exactly the same contacts. Take the $V_j$ to cover **all** gaining traces. For any desired drop $1\le d\le C$ such that
$$
             p-M(a)+a<|G|-M(C-d),
$$
a least failure forces some common trace with
$$
             C-|S|-|O(S)|<d+u(S)+\min(h,|X(S)|).                  \tag{4a}
$$
Indeed (1) bounds the selected gainers by $\min(h,|X(S)|)$ on every trace. Without (4a) this single output would exceed the smaller-cap order. For $d=0$ the same strict trace bound holds under $p\le M(a)-a$ by mark descent or order gain. In particular if every gainer link maps to a four-colourable common $L$ with the separated geometry, use $h=2$ independently of $t$ (for example take $L$ to be the disjoint union of the link graphs and one edge). The theorem does not supply the groups or separation at first-failure order.

## 3. Exact pin cost even after arbitrary bank changes

Use the graph of [CollectiveGuards §4](CollectiveGuards.md#4-a-sharp-family-including-guards-outside-the-links) with $m>h\ge1$, now allowing any fixed triangle-free $L$ with an edge. Keep the exterior unchanged. Reset the $m$ roots to arbitrary independent exterior rows and a triangle-free template joining disjoint rows. All their contacts are therefore bare. Charge one for each original root-to-pin contact absent. Only the two private pins per root count. The minimum cost at cap $C$ is exactly
$$
                        \boxed{m-\min(m,w_L(h)).}                          \tag{4}
$$

Recall the two independent banks $A,B$ of sizes $m,m-h$ with all cross edges, the quiet points $c_j,e_j$ seeing respectively $A-\{a_j\},A$, and $2m$ short paths. Write $a_0$ for the old block bound excluding the root. A chosen link edge, quiet pair, or just $e_j$ can be completed by one point per auxiliary pair, giving $a_0,a_0,a_0-1$ respectively when the bank allows it. The first option uses tip leaves and optimal path interiors. The same choices work for the latter two since neither contains a nonpermitted pair. The rank is $C=ma_0+m+4m$.

**Necessity.** Take all $t$ roots keeping both of their own pins. Their rows miss all auxiliary points and all short-path leaves because each is adjacent to one of those pins. Each such row must meet $A$ if $\chi(L)\ge3$. Otherwise choose all of $A$, all leaves of the short paths, and an edge in each link missed by that row. Such an edge exists because a single independent vertex cover would make $L$ bipartite. This exterior maximum could take the root.

Consequently those rows miss $B$ and every $e_j$. Each can see at most one $c_j$, because that requires its nonempty bank intersection to be exactly $\{a_j\}$. Write $f(i)=j$ if row $i$ sees $c_j$, leaving $f(i)$ undefined otherwise. The target can differ from $i$ and targets may repeat.

Use the induced template on these $t$ labels. In column $i$ with defined target put into entry $D_{ki}$ the points of link $f(i)$ seen by row $k$, identified with $V(L)$. For an undefined target use an empty column. These entries satisfy the independence and disjointness conditions. For an independent set $J$ of the retained labels, let $s$ be the number of **distinct** targeted blocks whose link has no edge missed by the rows of $J$. Take all of $B$, all short-path leaves and

* the quiet pair in each block not targeted by $J$,
* a missed link edge in each targeted block that has one,
* just $e_j$ in each remaining targeted block.

With the completions above this gives $C-h-s$ exterior points avoiding all rows of $J$. Hence $|J|-s\le h$. At least $s$ columns of $J$ are not missed, even if targets repeat. This proves (1) and the lower bound in (4). For bipartite $L$, $w_L(h)=\infty$ already by taking one independent covering shore everywhere and no template edges, so no necessity argument is needed.

**Sufficiency.** Keep $t=\min(m,w_L(h))$ roots on their original bare rows $\{a_i,c_i,p_{i0},p_{i1}\}$ with the table of §1 on their own links. At each other root replace only the contact to $p_{i0}$ in this bare row by a contact to one leaf of index zero on a distinct short path. These other roots have no template edges. All old root-to-link contacts have been discarded before installing the table. All added contacts are bare.

If no point of $B$ is used, the distinct bank contacts pay for all selected roots. If any pin is selected, the short paths and pins together contribute at most $3m$ when only one index is present. With both indices present they contribute at most $4m$ but **all** auxiliary points are forbidden, losing at least $m$ from the aggregate block bound (each block has at most $l=|L|+2$ basic points and $a_0\ge l+1$). Either saving pays for all roots.

It remains to consider a point of $B$ and no pin. Each selected changed root costs one point on a distinct short path. Among the selected table roots $J$, each nonmissed column costs one point in its own block. Its $c_i$ is excluded and the available link points are independent in $L$, so removing one point per nonpermitted pair leaves at most one basic point there. By (1) at most $h$ selected table roots are unpaid. The smaller bank supplies exactly this allowance. This proves (4).

For $\chi(L)\ge5$ and fixed $h$ the minimum number of withdrawn pin contacts is asymptotic to $m$, half of the original $2m$ contacts. For growing $h$ the number of roots allowed to retain both is exactly $\min(m,\exp(\Theta_L(h)))$ in the sense of (2). This is a width characterization, not a closed form for the finite table numbers.

## 4. At unrestricted order

Release all roots. Take $m$ groups, one index-zero leaf on each of $m$ different short paths. Every exterior selection has deficit at least the number of missed groups. With no pins this is the distinct path loss. With pins the preceding $m$-point saving applies. By §2 with no retained roots the order gain is
$$
                               M(m)-2m .
$$
This is superlinear by [Ramsey growth](RankLoss.md). The example has degree-two path centres and fails the singleton deletion price in a first failure. It isolates a cost of restricting how many contacts can move, without providing a counterexample to unrestricted recovery.

[Checks](pin_release.py) test the table extraction with repeated targets, the interactions at physical pins, the short paths and the anchor account.
