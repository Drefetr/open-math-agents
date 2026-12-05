# The five-high case from the local effective floors

Let $G$ be a $K_4$-free graph on 67 vertices with no safe fourteen-set. Write $H$ for the five vertices of bare degree at least six and $L$ for the 62 other vertices. Let $b(u)$ be the bare degree of $u$ and $c(u)$ its number of bare neighbors in $L$. The ordinary degree cap is thirteen. The independence number $a=\alpha(G)$ lies between nine and thirteen. Use the local effective floors $52,63,74,84,95$ at sizes nine through thirteen. [Independence lower bound](Order67IndependenceNine.lean) · [Order-67 manuscript](<Erdos 151 Order 67 Proof.md>)

For an independent set $I$ of size $r$ with $j$ highs, its bare degree sum is at most $5(r-j)+aj$, since every bare neighborhood is independent. Its effective sum is at most $5(r-j)+cj+2(5-j)$ if every selected high has at most $c$ bare low neighbors. This counts all contacts from low anchors, all low contacts from high anchors and at most two further contacts at each omitted high. An independent set that fails ordinary locality admits an enlargement by one that introduces at most two highs and discards at most one old vertex.

If $J$ is a maximum low independent eight-set, let $q$ count the low outsiders ordinarily unique to $J$, and let $r_H$ count its ordinary contacts to the highs. The low private fibers are cliques of size at most two. The ordinary low incidence count is at least $2(62-8)-q=108-q$. Therefore

$$
r_H+(16-q)\le 12.
$$

## Independence nine

Every low nine would be maximum and violate floor 52 with bare sum at most 45. Hence the low independence number is at most eight. Every low eight sees all five highs, since an omitted high could append to give a maximum nine with bare sum at most 49.

If $b(u)=9$, its bare neighborhood is a maximum nine-set and has seven excess contacts at $u$. With $j$ highs it has effective sum at most $45+4j-7$, so floor 52 forces $j\ge4$. Thus all four peers of $u$ are bare neighbors and form an ordinary independent set. No peer can have bare degree nine, since the same argument would force it to be bare-adjacent to the other peers. The bare neighborhood of $u$ consequently has bare sum at most $25+4\cdot8=57$ and effective sum at most 50. All highs therefore have bare degree at most eight. Every maximum nine chooses at least three highs, since its bare sum with two would be at most 51.

For any low eight $J$ and anchor $x\in J$, let $P_x$ be its ordinary private low fiber and let $S_x$ be the set of highs with $x$ as sole ordinary neighbor in $J$. A nonadjacent pair in $S_x$ could replace $x$ to make a maximum nine with two highs, so $S_x$ is a clique. For any $p\in P_x$, replacing $x$ with $p$ gives another low eight, so every member of $S_x$ must see $p$. If $|P_x|=2$, then $x$, its two adjacent private vertices and any element of $S_x$ would form a four-clique. If $|P_x|=1$, two elements of $S_x$ would give a four-clique with $x$ and its private vertex. If $P_x$ is empty, the triangle-free link at $x$ gives $|S_x|\le2$. Thus $|S_x|\le2-|P_x|$ in every case.

Put $s=\sum_{x\in J}|S_x|$ and $\delta=16-q$. Then $s\le\delta$. A high with $k\ge2$ ordinary contacts into $J$ forces $r_H\ge k+8-s$ by counting the other four highs. Therefore $k\le4$. A bare low seven could be enlarged to a low eight retaining at least six of its vertices. Indeed the incidence bound $17|I|\ge2|L|$ rules out an ordinary local low seven. The resulting low eight would have at least six contacts to the center. This proves $c(u)\le6$ for every high.

The effective cap for a maximum nine is now $55-j$, so it must choose exactly three highs and reach equality at 52. If $X$ is its chosen high triple, each of the two omitted highs has at least two bare contacts into $X$. Any independent high triple other than $X$ must therefore consist of both omitted highs and their common nonneighbor in $X$. There is at most one such common nonneighbor. Thus some high belongs to every maximum nine.

Every high is avoidable at independence nine. If deleting a high $u$ left independence at most eight, a maximum eight of the deletion would have ordinary degree sum at least $2(66-8)-16=100$ there, leaving room for at most four neighbors of $u$ among its vertices. Take six bare neighbors $C$ of $u$. Outsiders in the deletion missing $C$ form a clique of at most three vertices, since a nonadjacent pair would extend $C$ to an independent eight containing six neighbors of $u$. Each ordinarily unique fiber at $C$ is triangle-free and has independence at most two, since an independent triple could replace its anchor to give an independent eight retaining five neighbors of $u$. The fiber has size at most five by $R(3,3)\le6$. At least 57 outsiders see $C$, and the degree sum of $C$ in the deletion is at most 72, so at least 42 outsiders are ordinarily unique to $C$. The six fibers allow at most 30. This contradiction proves avoidability and excludes independence nine.

## Independence ten

Every maximum ten chooses at least three highs, since its bare sum with at most two highs is at most 60. A low nine would be ordinary local, since an enlargement to ten introduces at most two highs. Its bare sum of at most 45 would violate floor 52. Thus the low independence number is at most eight, and $c(u)\le8$ for each high.

Suppose a high $u$ has a bare low eight $C$. Every low eight $J$ retaining at least seven members of $C$ sees all five highs. If a high $v$ missed $J$, it would append to give a one-high nine of bare sum at most 50. Floor 52 would force this nine to enlarge to a maximum ten, which would have exactly three highs and retain at least six members of $C$. It omits $u$, has bare sum at most $35+3\cdot10=65$, and pays at least four excess contacts at $u$. Its effective sum at most 61 violates floor 63.

Apply the low incidence bound to $J=C$. The center uses eight high contacts and all four peers meet $C$, so all four meet it exactly once and $q=16$. At the sole anchor of any peer, both private low holders are present and adjacent. Replacing that anchor with either holder gives a low eight retaining seven members of $C$. The peer must see both holders, producing a four-clique with its sole anchor. Thus every high has at most seven bare low neighbors. At every possible width the effective cap for a maximum ten is then $5(10-j)+7j+2(5-j)=60$, against floor 63.

## Independence eleven through thirteen

At $a=11,12,13$, the raw caps for a maximum $a$-set with at most three highs are $73,81,89$, respectively, all below the corresponding floors. Any low $(a-1)$-set is therefore ordinary local and fails its floor. This gives low independence at most $a-2$. For a maximum $a$-set with $j\le4$, the effective cap is $5a+(a-9)j+10$, giving at most $73,82,91$. Thus every maximum $a$-set chooses all five highs.

An $(a-1)$-set choosing at most two highs is now ordinary local. Its bare sum is at most $7a-15$, giving $62,69,76$ against floors $63,74,84$. Since these sets are impossible, a low $(a-2)$-set is ordinary local and violates its own floor. Low independence is therefore at most $a-3$. All five highs belong to every maximum $a$-set and are independent, so their bare degrees are at most $a-3$. The resulting bare sums are at most $70,80,90$, respectively. This excludes the remaining independence numbers.
