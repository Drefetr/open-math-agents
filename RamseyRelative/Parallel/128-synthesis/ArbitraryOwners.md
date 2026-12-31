# Returning arbitrary owners after covering their individual links

The two-owner restriction in [BankCompletion](BankCompletion.md) can be removed at the cost of a controlled further deletion. The key is to choose a new comparison bank **after** covering the individual links. A second argument extends the simultaneous shore and packing conclusion from the previously uncovered set to almost the whole prescribed maximum.

## 1. Statement

Use a four-clique-free graph $G$ of safe rank $C$ and order $n>M(C)$ at the least failing cap. Here $M(j)=R(3,j+1)-1$ and $M(0)=0$. Safety excludes original bare pairs and triangles unless explicitly taken intrinsically in an induced graph. Write $d_F=C-|F|$ and let $c_F(Y)$ be the fewest omissions from $F$ to admit $Y$. Assume resistance to the net payment, namely
$$
        c_E(Y)\le |Y|+d_V+d_E+H
        \quad(V,E\text{ disjoint safe},\ Y\subseteq V).             \tag{1}
$$

**Finite return price.** Let $S$ be any maximum safe set, $P\subseteq S$ nonempty, and $U$ disjoint from $S$. Assume no triangle has one vertex in $P$ and two in $U$. Put $k=n-|U|$. For disjoint safe $W,R\subseteq U$ put $b=d_W+d_R+H$. For any integer $A\ge1$ set
$$
 L=2C+8Cb+C^2/A+1024(2A+5)b(1+C+(A+2)C).
$$
Then
$$
                 n-M(C-|P|)\le k+L,\qquad M(|P|)<k+L.              \tag{2}
$$
In fact after at most $L$ further deletions from $U$, **every** remaining safe selection can take all of $P$. This includes arbitrary edges inside $P$ and arbitrary original tips of those edges. A common cover of the individual link edges suffices to set up (2) by including the cover in the initial bill $k$.

**Packing consequence.** Fix $0<\epsilon<1/2$, $H=\lfloor C^{1-\epsilon}\rfloor$, and $\lambda=\epsilon/1000$. Put $m=\lfloor C^{100\lambda}\rfloor$ and $h=\lfloor C^{1-20\lambda}\rfloor$. For all sufficiently large $C$, given **any** maximum $S$, there is one exterior $U_2$ missing $O(C^{2-20\lambda})$ vertices of $G$ such that all but $O(C^{1-\lambda})$ vertices $s\in S$ have the following simultaneous properties.

* The link $G[N(s)\cap U_2]$ is bipartite. Apart from isolates, its shores have complementary constant adjacency vectors to a list of $m$ neighbours of $s$, one from each of the same $m$ disjoint banks outside $U_2$.
* In each link we can reserve a matching of size $h$ and $\lfloor m/10\rfloor$ neighbours from its list seeing every reserved vertex on one shore and none on the other. **All reservations are vertex-disjoint across owners.** In particular each such link in the full exterior contains an induced complete bipartite graph of sizes $\lfloor m/10\rfloor,h$ and a further matching from the large shore.

The list itself may share points across owners. The reserved sublists do not. No assumption on the graph of two-owner conflicts in $S$ is needed.

## 2. Clearing two-owner conflicts

Take the nominations between $S,W$ from [ProtectedPayment, Sections 1–4](ProtectedPayment.md), using $R$ as the third bank. Drop from consideration $W,R$, neighbours of the at most $8b$ removed bank points, and candidates with more than $A$ contacts in $W$. This excludes at most the first three terms of $L$, since every neighbourhood is safe and degrees are at most $C$.

For each remaining $x\in U$ with a blocker on $P$, choose such a blocker $B_x$ (a bare singleton or a pair completing a triangle). Take $K_x=N(x)\cap W$, preserving the entire price on $W$. Both lists survive the cleaning. There is **no original edge** between them. Indeed, for $s\in B_x$ and $w\in K_x$, the edge $sw$ would give a triangle $sxw$ with two points of $U$. This is precisely where $W\subseteq U$ is needed.

Greedily enforce independence of the candidates and disjointness separately of their blockers and supports. One choice rules out at most $1+C+(A+2)C$ candidates. By (2) of ProtectedPayment the selected number is less than $1024(2A+5)b$, since even original edges are absent between corresponding lists. Thus the last term of $L$ pays to discard every remaining candidate with a blocker on $P$.

There is now no conflict with one exterior point and the rest in $P$, and no conflict with one owner and two exterior points by hypothesis. Every intrinsically safe selection in the remainder is originally safe and can take $P$. Smaller-cap comparison gives the first bound in (2). Disjoint union and $n>M(C)$ give the second.

In applications choose $W,R$ as successive intrinsic maxima in $U$. A positive deficit $d$ after $l$ deletions satisfies $M(d)<l$ by smaller-cap comparison and disjoint union. Thus
$$
          b=O\big(H+\sqrt{(k+C)\log(k+C+2)}\big)                  \tag{3}
$$
by [classical Ramsey growth](RankLoss.md). The proof does not presume that the original maxima survive the covering operation.

## 3. Finding exchange partners for almost the entire bank

Here is a separate finite lemma for disjoint safe $S,W,R$, with $S$ maximum and $b=d_W+d_R+H$. For integer $A\ge1$, except for $O(A^2 b)$ points of $S$ one can assign a neighbour $t(s)\in W$ with **load at most five**. On one exterior outside the three banks, after excluding $O(C^2/A+CA^2 b)$ additional points, every link edge $xy$ at every assigned $s$ satisfies
$$
                    |N(t(s))\cap\{x,y\}|=1.                         \tag{4}
$$

First use [ExchangePrices](ExchangePrices.md) with source $W$, target $S$, group limit two and contact limit $A$. Remove its cleaned-away points and bank exclusions from the two banks for purposes of choosing records, leaving $S_0,W_0$. This costs $O(Ab)$ points. Pass to its common good exterior, losing $O(C^2/A+CAb)$ points outside the banks. Each $w\in W_0$ with two or more blockers on $S_0$ has a unique common centre there and two distinct tips. Its record avoids the exclusions. Assign each centre reached in this way one such $w$. These assignments are injective since each $w$ has only one centre. The two-direction link assertion of ExchangePrices gives (4) even though the centre is the target.

Write $D$ for the remaining points of $S_0$. Each $w\in W_0$ has **at most one** pair blocker contained in $D$, since otherwise its centre was already assigned. Form a simple graph on $D$ joining pairs tipped by some $w\in W_0$. On every $J\subseteq D$ the number of induced edges is at most
$$
                      c_{W_0}(J)\le |J|+d_{W_0}+H .
$$
Indeed distinct pairs require distinct omitted tips, and the upper bound uses $V=S$ in (1). Repeatedly remove vertices of current degree at most three. The final core has order at most $d_{W_0}+H$ by its minimum degree four. Discard this core and colour the removed vertices in reverse order with four colours. Within each colour there is no two-owner triangle tipped in $W_0$.

For each colour independently use the free substitutions of [BankCompletion, Section 2](BankCompletion.md#2-free-substitutions-on-the-uncovered-part) into $W_0$. To spell out the hypotheses, clean $W_0$ against these owners, losing at most $4b'$ points for $b'=d_{W_0}+d_R+H=O(Ab)$. Drop one chosen common centre for each nonempty blocker family. A bare singleton forces its unique choice. The entire colour can enter since no two of its members form a triangle with a remaining bank point. The cap therefore allows an injection to chosen centres after dropping at most the cleaned bank's deficit in owners. Every sublist of that injection can be exchanged. The proof of price equality in that section now loses $O(Ab')$ owners and $O(C^2/A+CAb')$ exterior points per colour. It only needs these simultaneous substitutions and (1). A safe pair $x,y$ tipping a link edge at $s$ forces omission of $s$ after substitution. If neither saw the old centre, undoing the swap would save that omission. Both cannot see it by four-clique-freeness. This proves (4) for the colour.

Intersect the four exteriors and the first one. There is one injection from the first step and at most four more from the colours. This proves the lemma. The argument never asserts that different colours can be substituted together.

## 4. Synchronizing, then reserving

Choose $m$ successive disjoint intrinsic maxima $W_i$ outside $S$ and one more for $R$. Their deficits are $O(C^{1-900\lambda})$ by the deletion estimate in (3), since $(1+100\lambda)/2<1-900\lambda$. Apply Section 3 with $A=\lceil C^{250\lambda}\rceil$ to each bank in parallel. Intersect the good owner sets and exteriors, excluding all banks. The owner loss is $O(C^{1-300\lambda})$ and the resulting $U_1$ misses $O(C^{2-150\lambda})$ vertices of $G$. Each remaining link edge on $U_1$ joins complementary vectors of adjacency to $t_i(s)$.

As in [BankCompletion, Section 3](BankCompletion.md#3-parallel-choices-and-one-later-choice), choose a further intrinsic maximum in $U_1$. Its deficit is $O(C^{1-70\lambda})$. Apply Section 3 again with this bank, the same $R$ and $A=\lceil C^{20\lambda}\rceil$. This costs $O(C^{1-30\lambda})$ owners and leaves $U_2\subseteq U_1$ with the stated loss. Each surviving link edge has one end adjacent to the new partner in $U_1$. That adjacency itself is a link edge on $U_1$, so the two vectors are the new partner's vector and its complement. The vector pair is now common across components.

Process these owners in any order. Greedily reserve up to $h$ disjoint link edges per owner in $U_2$, avoiding all previously used endpoints. Keep the endpoints of unfinished lists too. Delete the used set $Z$, of size at most $2Ch$. For the set $P$ of all unfinished owners there are **no** individual link edges on $U=U_2-Z$. Two-owner triangles may still be present. If $P$ is nonempty apply (2) with fresh banks in this $U$. Now
$$
 k=O(C^{2-20\lambda}),\qquad b=O(C^{1-9\lambda}),\qquad
 A=\lceil C^{3\lambda}\rceil,\qquad L=O(C^{2-3\lambda}).
$$
Hence $M(|P|)=O(C^{2-3\lambda})$, giving $|P|=O(C^{1-\lambda})$ by Ramsey growth.

For each completed owner at least half its coordinates see the same shore. Offer those partners for reservation. For any $j$ owners their union of offers has size at least $jm/10$ by the load bound and disjointness of the banks. Hall's theorem with $\lfloor m/10\rfloor$ copies per owner gives distinct partners. They all lie outside $U_2$. The displayed complete joins are induced in the link by triangle-freeness of the link. This proves the packing claim.

### Choosing the matching size

The same exterior and lists can also be used for a larger matching at the cost of a larger owner exception. For example take any fixed $a>7$ and $h=\lfloor C/(\log C)^a\rfloor$. Now $k=O(C^2/(\log C)^a)$, so (3) gives $b=O(C/(\log C)^{(a-1)/2})$. With $A=\lceil(\log C)^{(a-1)/6}\rceil$ we get $L=O(C^2/(\log C)^{(a-1)/6})$ and at most
$$
                     O\big(C/(\log C)^{(a-7)/12}\big)
$$
unfinished owners. The partner reservation uses the same Hall argument. This is an alternative run of the greedy packing, with no claim that different choices of $h$ are nested.

## 5. Boundary of the argument

The further bill $L$ in (2) can dominate $k$. The argument excludes a cheap common cover of too many individual links under (1). It does not supply such a cover. The packed matchings give a specific reason that one cannot just discard a small neighbourhood shared by all owners. Nor does (1) failing by itself contradict the Ramsey comparison. These are paper results with [finite checks](arbitrary_owners.py).
