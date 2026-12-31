# Joint blocker coverage removes the matching alternative

**Theorem.** Let $H$ be four-clique-free, with safe rank at most $c$. Safety forbids bare edges and triangles in $H$. Let
$$
             d=c-\max\{|S|:x\in S,\ S\text{ safe in }H\}.
$$
For every fixed $A>0$ and sufficiently large $d$, either one can add more than $Ad$ vertices at cap $c$, or there are $\exp(\Omega_A(d))$ **inclusion-maximal** safe selections of deficit below $d/2$, pairwise separated by $\Omega_A(d)$ in symmetric difference on $N_H(x)$. There is no restriction on the triangle link, including its ordered induced matchings.

In a maximum-order first failure use $H=G-Y$, $c=C$, $E=|Y|$. Alternatively when $c=s(H)<C$ use $E=M(c)-|H|$ by smaller-cap comparison. A gain above $E$ is impossible. Thus $E\le Ad$ forces the second outcome. Every further prescribed deletion of $O(d)$ points avoiding $x$ works as well with the same cap and the correspondingly increased bill. Intrinsic safe sets after induced deletion were safe before it, so the new deficit cannot decrease. Maximality refers to the actual remainder used.

The [factor two](ComplementRows.md) was sharp for charging only the largest individual threshold used. Here a selection must avoid the union of blockers covered by **all** its selected sites. A family of triples already illustrates why this matters. Section 3 gives a short proof for any fixed $A$. Section 4 gives a stronger polynomial tradeoff.

## 1. The shadow certificate

Fix an alphabet $[n]$. Label each vertex $v$ of a simple triangle-free template $Q$ by a subset $A_v\subseteq[n]$. Adjacent vertices must have disjoint labels. Define the pair shadow
$$
             P(I)=\bigcup_{v\in I}\binom{A_v}{2}.
$$
Suppose every independent $I$ of $Q$ satisfies
$$
                         |I|\le B|P(I)|.                              \tag{1}
$$
Labels may repeat. This is a bound on each entire selection, including independent sets of sites with disjoint labels.

Give each point of $N=N_H(x)$ one symbol. Attach site $v$ to precisely those points whose symbol belongs to $A_v$. No four-clique arises. The neighbourhood $N$ is triangle-free, template edges stay bare by row disjointness, and no bare edge of $H$ acquires a tip because an edge inside $N$ already has tip $x$. Thus every safe output has an old part safe in $H$ and an independent site part $I$. At $x$ the original blockers are bare neighbour singletons and pairs of neighbours completing triangles. A pair with its two distinct symbols in $P(I)$ cannot be fully selected, since a single selected site sees both. A bare neighbour whose symbol occurs in a selected label is excluded as well. Its site contact stays bare by isolation inside $N$ and disjointness on template edges.

## 2. One colouring for all maximal selections

Put $r=\lfloor d/4\rfloor$, $\lambda=r/n^2$. Let $K$ be the maximum number of inclusion-maximal safe $T$ of deficit $j=c-|T|<d/2$ separated pairwise by more than $\lambda/2$ on $N$. Suppose
$$
              K\binom n2 e^{-\lambda/4}<1,\qquad \lambda\ge4B.         \tag{2}
$$
Then we can add $h|Q|$ vertices at cap $c$, where $h=\lfloor\lambda/(2B)\rfloor$.

Each such $T$ misses $x$. Its blockers have transversal number at least $d-j+1$ by inserting $x$ after a transversal is removed. A maximal disjoint list therefore has at least $r$ members. Choose $r$ at each representative in a maximum separated family. Give every contact an independent uniform symbol. Pad each singleton in a list with a private dummy bearing another independent uniform symbol. Dummies are only for counting and never installed. For a fixed representative and a fixed unordered pair of different symbols the number of listed blockers bearing exactly that pair is binomial with mean $2\lambda$. The probability of fewer than $\lambda$ is at most $e^{-\lambda/4}$ by the binomial lower tail. By (2) one assignment works simultaneously. A dummy in a covered pair is harmless since its real singleton has a covered symbol.

Every relevant maximal $T$ now has one disjoint list with at least $\lambda/2$ blockers per symbol pair. Use a representative within distance $\lambda/2$ and keep its blockers still contained in $T$. Disjointness means at most $\lambda/2$ losses **in total**. This same list works for all site selections.

Blow each template vertex up to $h$ independent copies with complete adjacency on template edges. A selected site set projects to an independent $I$ and has size at most
$$
              hB|P(I)|\le(\lambda/2)|P(I)|\le r/4 .
$$
If the old part $S$ has deficit at least $d/2$ we are done. Otherwise extend $S$ to a maximal safe $T$ in $H$. At least $(\lambda/2)|P(I)|$ disjoint blockers in its list each lose a real point in passing to $S$, by Section 1. Thus $c-|S|\ge |T-S|$ pays all selected sites. This uses neither independent choices of compatible rows nor an assumption that arbitrary near-maxima remain maximal under deletion.

## 3. A short construction for arbitrary constant gain

An intersecting family $\mathcal F$ of distinct triples has at least $|\mathcal F|$ different pairs in its shadow. Indeed its pair incidence columns are independent over the reals. In a vanishing linear combination with coefficients $a_F$, summing over pairs through a point gives zero point sums, and summing all pairs gives zero total. For each $D\in\mathcal F$ this implies
$$
           \sum_{F\in\mathcal F} a_F
            (|D\cap F|-1)(|D\cap F|-2)=0
$$
by expansion in pair, point and constant functions. Only $2a_D$ survives.

Fix $n\ge 6$ and put $L=\binom n3$. Make $b$ sites of every triple type. Independently join disjoint types site by site with probability $b^{-3/4}$. With probability tending to one, in every independent selection the types contributing at least $b/L$ sites intersect pairwise. Indeed a fixed selection violating this has probability at most $\exp(-b^{5/4}/L^2)$ of independence and there are at most $2^{Lb}$ choices. Expected triangles are $O_n(b^{3/4})$, so a common outcome loses $o(b)$ vertices on deleting one per triangle. Its heavy types contribute at most $b|P(I)|$ by the triple lemma, and the others contribute at most $b$. Consequently (1) holds with $B=2b$ and $|Q|\ge Lb/2$ for some finite $b=b(n)$.

For fixed $n$ and large $d$, (2) thus gains at least $rL/(16n^2)$ sites. Choose $n$ large enough in terms of $A$ to beat $Ad$. Failure of the first inequality in (2) gives the stated exponential packing. This proves the theorem without any asymptotic Ramsey estimate.

**Finite check beyond two.** Take 28 triangles sharing just $x$, one per pair of eight symbols, and mark the two noncentral vertices by those symbols. The cap is 56 and $d=27$. Use all 56 triples once, adjacent exactly on disjointness. There is no triangle of sites since nine symbols would be needed. Each independent family is intersecting and its shadow costs at least its size in distinct old triangles, one omitted endpoint per triangle. This pays for all sites when the centre is absent. When the centre is present at most 28 other old points are possible and an intersecting family has at most 21 members. Indeed at most three of the eight cyclic triples can occur in any ordering, since after fixing one starting at zero the other possible starts pair off as $1,-2$ and $2,-1$ with disjoint intervals inside each pair. Average over orderings. Thus we gain 56 sites at cap 56, above $2d=54$. Even the individual nominal width $3/8$ gives a quadratic budget below four, while the template contains the 21 triples through one symbol as an independent set. This control is below Ramsey order and illustrates the joint certificate, without claiming optimal recovery on a windmill.

## 4. Uniform growth of the templates

There is an absolute $B$ such that for every sufficiently large $n$, (1) is attainable with $n^3$ sites. The fixed label size 14 below is just a convenient choice for slack.

**Choosing labels.** Give $N_0=n^3$ sites independent uniform 14-subsets. For a graph $J$ on the symbols with $s\ge1$ edges write $V_J$ for sites whose label forms a clique in $J$. There is an absolute constant $D$ for which simultaneously
$$
 \begin{aligned}
 |V_J|&\le Ds &&(s\le n^{5/3}),\\
 |\{v\in V_J:i\in A_v\}|&\le Ds &&(i\in[n],\text{ all }s).
 \end{aligned}                                                       \tag{3}
$$
To check this, expose a random ordered label as seven disjoint pairs. The probability of the clique condition is at most $C_0(s/n^2)^7$ by counting ordered edges. For a prescribed symbol, first require it in the label and use six pairs of the remaining thirteen points, giving at most $(C_0/n)(s/n^2)^6$. Here $C_0$ is absolute. Put $R=n^2/s\ge2$. The corresponding means divided by $s$ are at most $C_0 n/R^6$ and $C_0/R^5$. In the first range $n\le R^3$, so both ratios are at most $C_0/R^3$. A binomial count of mean $\mu$ exceeds $Ds$ with probability at most $(e\mu/(Ds))^{Ds}$ by counting subsets of trials. Choose integer $D$ large enough that this is at most $R^{-10s}$. There are at most $(eR)^s$ graphs and at most $n+1$ tests per graph. The union bound tends to zero, splitting at $s=n$ where the smaller sizes have $R\ge n$ and larger ones have exponential decay in $s$. Fix such labels.

**Choosing edges.** Allow all pairs of sites with disjoint labels. Put $B= 32D$. For any site set $I$ of size $a>B s$, $s=|P(I)|$, apply (3) with $J=P(I)$ regarded as an edge set. Then $s>n^{5/3}$ and each site of $I$ intersects at most $14Ds<a/2$ labels of $I$ including itself. Thus more than $a^2/4$ pairs are allowed.

Keep each allowed edge independently with probability $p=n^{-8/5}$. With probability tending to one every such $I$ receives at least $pa^2/8$ edges by the binomial bound and a union bound over at most $N_0^a$ sets at each size, since $pa\gg\log n$. We must remove triangles without emptying any of these sets. For a fixed $I$ there are at most $a^2 N_0$ candidate triangles containing an edge internal to $I$. The probability that $k=\lceil pa^2/32\rceil$ edge-disjoint such triangles occur is at most
$$
           \binom{a^2 N_0}{k}p^{3k}\le(32e N_0p^2)^k .
$$
Since $N_0p^2=n^{-1/5}$ the same union bound tends to zero. In a common outcome remove all three edges of each triangle in a maximal edge-disjoint triangle packing. No triangle remains, and fewer than $3pa^2/32$ edges are lost inside any tested $I$. Thus every violation of (1) still contains an edge. This proves the uniform construction.

## 5. Tradeoff and remaining gap

Combining (2) and Section 4, for every sufficiently large alphabet size $n$ with $r/n^2\ge4B$, one can gain at least $rn/(4B)$ sites or there are at least
$$
              \exp(r/(4n^2))/\binom n2
$$
maximal selections separated on the link by more than $r/(2n^2)$. In particular if the bill is $E$ and $d$ grows, put $A_*=\max(1,E/d)$. Choosing $n=\lceil C_1 A_*\rceil$ with a sufficiently large absolute $C_1$ beats the bill. For $A_*\le c_1\sqrt{d/\log d}$ with $c_1$ sufficiently small, the forced packing then has log size and separation both $\Omega(d/A_*^2)$. No claim of uniform constants in Section 3 alone is required.

This removes the matching exception in the linear regime and gives a superlinear range as well. The comparison remains open. A maximum-order graph could have no large deficit at a useful price, or supply the many distinct maximal selections required here. The theorem concerns maximal selections, which can have positive deficit.

[Finite checks](joint_shadows.py) exercise the actual site conflicts, the pair charging argument including singletons and the triangle removal step.
