# Fixed witnesses forced by independent exchanges

[InternalWitnesses, Section 6](InternalWitnesses.md#6-turning-the-reservations-into-simultaneous-exchanges) gives many independent choices of exchanges. Varying **all other choices** when testing one switch forces a witness among the points that never move. A single such witness can be made to avoid an entire exterior common neighbourhood. This gives a Ramsey lower bound on the fixed part, including for the sublinear family in that theorem.

## 1. The family and a common exterior

Work in one four-clique-free graph $G$ of safe rank $C$. Safety excludes original bare edges and triangles. Write $d_F=C-|F|$ and $c_F(X)$ for the fewest omissions to admit $X$ into a disjoint safe $F$. Suppose that for disjoint safe $V,E$ and $Y\subseteq V$,
$$
                   c_E(Y)\le |Y|+d_V+d_E+H.                         \tag{1}
$$
Take a fixed set $B$ and $l$ disjoint adjacent pairs outside it. Every selection of $B$ and one end per pair is safe, with deficit $d$. Call these selections rows and their union $T$. Fix a safe comparison $R$ disjoint from $T$ and put $D=d+d_R+H$.

For integers $A\ge1$, $q\ge A+1$ there is $U$ outside $T\cup R$ with
$$
             k=n-|U|\le 3C+2C^2/A+4Dq(1+C+2AC)                    \tag{2}
$$
such that each $x\in U$ has at most $A$ contacts on $T$ and every safe $X\subseteq U$ of size at most $q$ has **the same price on every row**. No switch is excluded.

Indeed for any safe exterior group $X$ and any row $F$,
$|c_F(X)-c_R(X)|\le D$. Insert $X$ at minimum cost into $R$ and use the resulting set as $V$ against $F$ in (1), then reverse. This is the comparison of [ExchangePrices](ExchangePrices.md). In particular the difference between any two rows is at most $2D$ for arbitrary group size.

Discard points with more than $A$ contacts by the degree bound $C$. Greedily take groups violating equality against one reference row. After each choice exclude the closed neighbourhood of the group and all exterior neighbours of its contacts on $T$ and of their mates when paired. This costs at most $q(1+C+2AC)$ points. Unrelated coordinates do not affect the price, so choices for later violations can be combined with earlier ones. The groups are anticomplete with disjoint row contacts, giving additivity on both rows tested. Combining violations of each sign separately yields at most $4D$ groups in total by integrality. This proves (2).

## 2. A witness that cannot move

For an ordered switch $(a,b)$ let $x\in U\cap N(a)\cap N(b)$ and put
$$
                         Y=U\cap N(a)\cap N(x).
$$
If $Y$ is nonempty, there is a point
$$
 \boxed{z\in B\cap N(b)\cap N(x),\quad z\notin N(a),\quad
                         N(z)\cap Y=\varnothing.}                  \tag{3}
$$
The same $z$ works for every member of $Y$, however large $Y$ is.

First, each link edge on $U$ at $a$ has exactly one end seeing $b$. Both cannot see it by four-clique-freeness. If neither saw it, the two ends form a safe pair forcing the omission of $a$. Switching to $b$ saves that omission, contrary to equal prices.

Now $Y$ is independent and misses $b$ by four-clique-freeness. For any nonempty $Y_0\subseteq Y$ with $|Y_0|\le A$, the group $X=\{x\}\cup Y_0$ is safe. Its only edges are tipped by $a$. In every other switch choose an end outside $N(b)\cap N(x)$. This is possible because that common neighbourhood is independent and the alternatives are adjacent. Denote the resulting row without the tested position by $F_0$.

On adding $a$ to $F_0$ the price for $X$ is exactly $1+c_{F_0}(X)$, since $a$ is forced out. The same price holds on adding $b$. Thus after **any** minimum omissions on $F_0$ there must be a remaining point $z$ making a triangle with $b,x$. Indeed $b$ sees only $x$ of the group and $bx$ is marked. All such remaining points are fixed by the choice of the other switches. They miss $a$ by four-clique-freeness and miss $Y_0$ because any contact there would already have forced their omission via $x$.

If no point works for all of $Y$, take one offending member of $Y$ for each point of $B\cap N(b)\cap N(x)$. There are at most $A$ points to defeat. If the list is empty use any one member of $Y$. Applying the preceding test gives a contradiction. This proves (3). In particular if $x$ is nonisolated in both links, the two directions give distinct fixed witnesses, one adjacent to each alternative and missing the other.

### Shared demands at one tip

There is a simultaneous form. Fix $x\in U$ seeing both ends of a list of ordered pairs $(a_i,b_i)$. Let $Y_0\subseteq U-\{x\}$ have size at most $A$, with $X=Y_0\cup\{x\}$ safe. Suppose every $a_i$ sees a point of $Y_0$ adjacent to $x$, no $b_i$ sees $Y_0$, and the $b_i$ are independent. For a set $J$ of these indices put
$$
 L_J=N(x)\cap\bigcup_{i\in J}N(b_i).
$$
Let $f(J)$ count fixed points in $L_J$ missing every member of $Y_0\cap N(x)$, and $e(J)$ count switches **outside the whole list** with both ends in $L_J$. Then
$$
                          |J|\le f(J)+e(J).
$$
Indeed choose all $b_i$ on the list and minimize the number of outside choices in $L_J$, which gives exactly $e(J)$. Compare with choosing all $a_i$ on the list, keeping those same outside choices. The latter requires deleting the entire list to admit $X$. Starting instead with all $b_i$, omit the list outside $J$ and take minimum omissions from the common part. Contacts with $Y_0\cap N(x)$ have already forced out every point of $L_J$ seeing any of them. Dropping at most $f(J)+e(J)$ more points now suffices because all remaining conflicts use $x$ and a $b_i$, with $b_ix$ marked and the $b_i$ independent. Equal prices prove the bound. In particular if $e$ vanishes on the whole list, Hall gives distinct fixed witnesses. The single-switch proof automatically has $e=0$ by four-clique-freeness.

## 3. Ramsey price on the fixed points

Assume $n>M(C)$ at the least failing cap. Choose any subset of $p$ switches and orient each arbitrarily as $(a_i,b_i)$. For every $i$ and every nonisolated common tip $x$ in the link at $a_i$ on $U$, choose one witness from (3). Let $Z$ be the union of the chosen fixed points, with arbitrary reuse, and $P=\{a_i\}$. Every link edge at an owner in $P$ meets $U\cap N(Z)$ by its unique common tip. Take a row containing $P$. By [ThreeBankPrice, Section 4](ThreeBankPrice.md#4-exact-ramsey-jump-after-a-common-cover), for
$$
            j=\left\lceil (p/101-d-H)/2\right\rceil>0
$$
we obtain
$$
             k+C+C|Z|\ \ge\ k+C+|U\cap N(Z)|
                        \ \ge\ n-M(C-j)>M(j).                       \tag{4}
$$
This uses the original neighbourhoods, not a comparison between independently chosen extremizers. The estimate is uniform over the subset, orientations and witness choices. In particular $Z$ can be replaced by the union of $B\cap(N(b_i)-N(a_i))$. The two available sets for opposite orientations of a single switch are disjoint.

There is also a useful condition involving **no** choice of witnesses. Let $U_0$ consist of the points of $U$ missing all of $B$. Then no switch endpoint has any link edge inside $U_0$. If $B$ is empty the entire common exterior works. Thus an almost full family of adjacent independent exchanges cannot simply be extended until every position moves.

## 4. The error fits both branches

Suppose $D=O(C^{1-\gamma})$ with fixed $0<\gamma<1/2$. Use $A=\lceil C^{\gamma/3}\rceil$ and $q=A+1$. Then $k=O(C^{2-\gamma/3})$. If $l=\Omega(C^{1-\beta})$ with $0\le\beta<\gamma/6$, (4) for any fixed positive fraction of the positions gives
$$
                |Z|=\Omega\left(\frac{l^2}{C\log C}\right),\qquad
                |U\cap N(Z)|=\Omega\left(\frac{l^2}{\log C}\right). \tag{5}
$$
Indeed $j=\Omega(l)$, and $k+C=o(l^2/\log C)$, so apply [Ramsey growth](RankLoss.md). For linear $l$ this reaches a positive fraction of the order since $n\le M(C-1)+C+1$ by closed neighbourhood deletion. In particular it forces $|B|=\Omega(C/\log C)$, excluding $l=C-o(C/\log C)$ under this power-saving deficit and payment hypothesis.

For the family of InternalWitnesses with $H\le C^{1-\epsilon}$ choose its allowed threshold $L=C^{1-\epsilon/10}$. A comparison $R$ of deficit $O(\sqrt{C\log C})$ exists after deleting $T$ of size at most $2C$ by smaller-cap comparison and disjoint union. In the first branch take $(\beta,\gamma)=(\epsilon/10,\epsilon)$, and in the second $(0,\epsilon/10)$. Thus (5) applies to the actual family from either branch. The threshold matters because the common exterior loss must be negligible compared with the Ramsey order at rank proportional to $l$.

### A payment without a fixed power hypothesis

For $l\ge\eta C$ with fixed $\eta>0$, take the same fresh $R$. There is a constant $c_\eta>0$ such that for large $C$ at least one of
$$
         |B|\ge c_\eta C/\log C,\qquad
         d+H\ge c_\eta C/(\log C)^3
$$
holds. Indeed if both fail, $j$ for the full list is at least $\eta C/404$, so $M(j)\ge c'_{\eta} C^2/\log C$. Take $A=\lceil K\log C\rceil$, $q=A+1$ in (2). Choose $K$ large enough that $2C^2/A$ uses less than a quarter of this lower bound. Then $D\le 2c_\eta C/(\log C)^3$ eventually. Choose $c_\eta$ sufficiently small relative to $K,c'_\eta$ so that the term $4Dq(1+C+2AC)$ and the cost $C|B|$ together use less than half. This contradicts (4) since the remaining linear terms are negligible. In particular a full family at the cap with no fixed vertices forces $H=\Omega(C/(\log C)^3)$.

## 5. What remains

The family supplied by InternalWitnesses can still have a large fixed part. The witnesses of (3) are private to neither the tip nor the switch. The new obstruction is the need for fixed points with both the required adjacency and the simultaneous avoidance property across all orientations. We do not yet have an upper bound contradicting (4), or an order gain from the alternative large payment.

[Finite checks](fixed_witnesses.py) exercise avoidance across competing switches, the group test and the exponent margins.
