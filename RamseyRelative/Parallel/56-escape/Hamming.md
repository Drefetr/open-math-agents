# A transversal with many private maximum supports

This is a finite existence proof. We give explicit parameters so that a deterministic search, though very expensive, can replace the random choice. Denote a closed Hamming ball by $B_a(z)$. Identify words with subsets of $[n]$ and use symmetric difference distance.

## 1. Maximum anticodes

Here is a proof of the even binary diameter bound with its equality case. For $n\ge 2a+1$, a family of diameter at most $2a$ has size at most
$$
 V(n,a)=\sum_{j=0}^a\binom nj.
$$
For $n\ge 2a+2$ equality requires a ball of radius $a$.

Compress one coordinate towards zero. Replace a set containing that coordinate by its deletion whenever the deletion is absent, simultaneously for the coordinate. Size is preserved. An increased distance could only involve a moved set and one retaining the coordinate. The latter's deletion was already available, giving that distance to the former original. Iterate to a downset by decreasing total member size. In this downset $|A\cup B|\le 2a$ for every two members, by taking $A\setminus B$ and $B$.

For this union bound shift $j$ to $i<j$ in every member containing $j$ and missing $i$ if the replacement is absent. Work simultaneously for a fixed pair and iterate until stable, decreasing the sum of coordinate labels. A larger union requires a moved member and an unmoved one containing $j$ but not $i$. The shifted version of the unmoved member was present, giving the same large union with the original of the moved member.

For a stable family with this union bound, split off coordinate $n$. The section avoiding it has union bound $2a$. In the section containing it, after removing $n$, the bound is $2a-2$. Indeed if a union there had size $2a-1$, some $i<n$ would be unused. Shift $n$ to $i$ in one parent and retain $n$ in the other. Stability puts both in the family and their union is too large. Both sections remain stable on $[n-1]$. Pascal induction gives the bound. Use $a=0$ as a base, and for $n=2a+1$ use at most one of each complementary pair. Balls attain the diameter bound.

At equality for $a>0$ and $n\ge 2a+2$, both sections attain their bounds. By induction in the stable union argument, the stripped section through $n$ consists of all sets of size at most $a-1$, since $n-1\ge 2(a-1)+2$. A member avoiding $n$ of size at least $a+1$ is impossible. Choose $a-1$ coordinates disjoint from an $(a+1)$-subset of that member and adjoin $n$ to them. Thus the stable family is the ball about zero. Reversing the shifts preserves the size distribution, hence this entire ball.

Finally suppose one downward compression gave a ball. The centre has bit zero there by downward closure in that bit (there are boundary fibres). Relative to the other centre bits the two choices of bit were both present at distances below $a$, neither above $a$, and exactly one at distance $a$. On the boundary, two disjoint $a$-subsets of the other $n-1$ coordinates must have chosen the same bit, or the original diameter exceeds $2a$. Disjointness connects the boundary. Sets differing by one exchange have a common disjoint $a$-set since $n-1\ge 2a+1$, and exchanges connect all sets. The boundary bit was therefore constant, giving a ball before the compression too. This proves the assertion by reversal.

## 2. The threshold product of edges

Take $n=3a+1$, $a\ge1$. In the $n$-fold product of $K_2$ join words adjacent in at least $2a+1$ coordinates. Call this $J$. Each neighbourhood is $B_a(\bar v)$ about the complementary word and the degree is $r=V(n,a)$. No triangle is possible since the sum of three pairwise distances is at most $2n<3(2a+1)$. Two distinct nonadjacent vertices have a midpoint within distance $a$ of both along a shortest cube path. Its complement is a common neighbour. Thus the diameter is two. By §1 the independence number is $r$ and the supports are exactly the balls $B_a(z)$.

Distinguish the zero word. Then $S=N(0)$ consists of weights at least $2a+1$. The supports in $\mathcal A$ have centres of weight at least $a+1$, those in $\mathcal B$ at most $a$. In fact the original $\mathcal P$ is empty. Any two intersecting radius-$a$ balls have at least two common points here. For centres at distance $2\le d\le 2a$ use distinct points at distance $\lfloor d/2\rfloor$ along shortest paths, for distance one take both centres, and equal centres give a whole ball.

## 3. Boundary centres avoiding small sets

Fix any integer $h\ge1$ and take
$$
 a=40000h,\qquad b=4h,\qquad t=2^{40h}.
$$
We show two properties.

* Every set of at most $b$ **nonzero** words is missed by some ball centred at weight $a$, hence by a member of $\mathcal B$.
* There is a list $\mathcal Z$ of $t$ centres of weight $a+1$ such that for every set of at most $b$ words some $B_a(z)$ with $z\in\mathcal Z$ misses the set. Distinct list entries satisfy $|z\setminus z'|>a/2$.

Here “misses” means disjoint. Start with an independent sample $Z$ of coordinates, each included with probability $3/8$. For each prescribed nonempty word $U$ the decreasing event $|U\cap Z|<|U|/2$ has probability at least $1/4$. Indeed fair coins give that much by symmetry, since the tie probability for positive even size is at most $1/2$ (the central binomial fraction decreases). Decreasing events in a product of bits are positively correlated. To see this, condition on the last bit, use induction on the other bits, and note that the two conditional probabilities are decreasing functions of one bit, hence their covariance is nonnegative. Apply this repeatedly to intersections. All requested events hold together with probability at least $4^{-b}$.

The probability $|Z|\le a$ is bounded by
$$
 (5/4)^a\,\mathbb E (4/5)^{|Z|}=(5/4)^a(37/40)^n
 <(99/100)^a<2^{-a/100}.
$$
For $s=a$ or $a+1$, thin to a uniform $s$-subset when possible and resample uniformly otherwise. The result is uniform by symmetry. On the joint event with $|Z|>a$, thinning preserves all the inequalities. Thus with probability at least $p=2^{-8h-1}$ the resulting $z$ has distance greater than $a$ from every requested nonempty word. This proves the first property. For the second, zero is missed automatically.

Take $t$ independent uniform $(a+1)$-subsets. Pad each request to $b$ entries using a blank. With at most $2^{(n+1)b}$ requests, the probability any is unanswered is at most
$$
 2^{(n+1)b}\exp(-pt)\le 2^{500000h^2}\exp(-2^{32h-1})<1/4.
$$
For the last inequality use $2^{32h-1}\ge 2^{31}h^2$. For a fixed first centre $z$, a second $z'$ with $|z\setminus z'|\le a/2$ contains at least half of $z$. Expanding the product of $1+\mathbf1_{i\in z'}$ over $i\in z$ gives
$$
 \mathbb E 2^{|z\cap z'|}\le(1+3/8)^{a+1},
$$
since the probability of containing any $j$ specified coordinates is at most $((a+1)/n)^j\le(3/8)^j$ by sampling without replacement. The bad-pair probability is at most $(11/(8\sqrt2))^{a+1}<(99/100)^{a+1}$. Summed over fewer than $t^2$ pairs it is below $2^{80h-400h}<1/4$. A list satisfying both requirements exists. One can take the lexicographically first such list by finite enumeration.

## 4. Assign the layers

Choose $F\subseteq S$ meeting **every** member of $\mathcal A$ but meeting each listed ball in **exactly one** point. Its indices will receive the selectors. All $S\setminus F$ indices retain layers of the same capacity with no contacts to the core.

For a centre $y$ of weight $a+1$ its ball meets $S$ precisely in
$$
 U_y^*=\{s\supseteq y: |s|=2a+1\}.
$$
A uniform member of $U_y^*$ adds $a$ coordinates out of $2a$. Its chance to contain a prescribed other centre $z$ is at most $2^{-|z\setminus y|}$. For each listed $y$ keep one $s_y\in U_y^*$ containing no other listed centre. This is possible by separation and $t2^{-a/2}<1$. Form $F$ by removing $\bigcup_{z\in\mathcal Z} U_z^*$ from $S$ and putting back the $s_z$. The listed intersections are as claimed.

For an unlisted $y$ of the same weight there is at most one listed $z$ with $|z\setminus y|\le a/4$ by the triangle inequality on this constant-weight level. Its containment probability is at most $1/2$. All others together cost at most $t2^{-a/4}<1/2$. Some member of $U_y^*$ survives. Centres heavier than $a+1$ have a point of weight at least $2a+2$ in their ball, by adding at most $a$ coordinates if necessary. These points were never removed. This verifies the claim using the complete support description.

## 5. The two-transversal price grows

For any $X$ hitting $\mathcal A$ each $j\in X\setminus S$ has a neighbour in $X$. Indeed $N(j)$ is a member of $\mathcal A$, including when $j=0$. Consequently $|X\setminus S|\le2e(X)$. If $0\in X$ then also $|X\cap S|\le e(X)$. Thus for $e(X)\le h$ and $0\in X$ the entire $X$ would have size at most $3h$, contradicting the listed-ball property. Two hits of cost at most $h$ each therefore have at most $4h$ nonzero words outside $S$ between them and neither contains zero. The first part of §3 supplies a common missed member of $\mathcal B$, which avoids $S$ automatically. This proves $\mu>h$, even with separate budgets on the two rows.

The index proof is the same whether all layers are selectors or selectors are confined to $F$. In the former case the empty $\mathcal P$ gives price zero by [Repairs §3](Repairs.md). In the latter case [the main proof](README.md) uses the listed balls to force price greater than $h$. Thus the **same index graph** gives different prices when the layer hypotheses change.
