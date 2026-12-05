# The six-high case from the local effective floors

Assume an order-67 $K_4$-free graph with no safe fourteen-set and exactly six highs. Let $a$ be its ordinary independence number, $b(u)$ the bare degree of a high, and $c(u)$ its number of bare low neighbors. There are 61 lows. The ordinary independence bounds give $9\le a\le13$. Use the effective floors $52,63,74,84,95$ at ordinary local ranks nine through thirteen. The argument excludes every value of $a$ in this range. [Five-high counting lemmas](Order67FiveHighViaFloors.md) · [Independence lower bound](Order67IndependenceNine.lean)

For an independent $r$-set with $j$ highs, the raw cap is $5(r-j)+aj$. If each selected high has at most $c$ bare low neighbors, the effective cap is $5(r-j)+cj+2(6-j)$. The latter bound also charges every contact from a selected low to an omitted high. In particular, a high $u$ outside the set with $q$ retained bare low neighbors reduces the cap by $q$. [Checked contact inequality](Order67BarePacking.lean)

## Independence ten

A maximum ten uses at least three highs, since the two-high raw cap is 60. Any low nine would therefore be ordinary local and fail floor 52. The low independence number is at most eight, so every high has at most eight bare low neighbors.

Suppose $u$ has a bare low eight $C$. Every low eight $J$ retaining at least seven members of $C$ sees all six highs. Otherwise append a missed high to make a one-high nine of raw sum at most 50. This set would have to enlarge to ten, with exactly three highs and at least six retained members of $C$. It omits $u$, has raw cap 65, and pays at least four excess contacts at $u$, giving effective sum at most 61.

For $J=C$, at least thirteen ordinary contacts go to highs, eight to $u$ and at least one to each peer. The low incidence bound is $106-q$, where $q\le16$ counts the ordinary unique low outsiders. Since the whole degree sum is at most 104, there are at most fourteen high contacts and $q\ge15$.

If a peer has a sole contact at a low anchor with two ordinary private holders, replacing that anchor by either holder produces a low eight retaining seven old vertices. The peer must meet both such eight-sets, yielding a four-clique with the anchor and its private pair. Thus every singleton peer attaches to an anchor with at most one private holder. At least four peers are singletons. If $q=16$, there is no such anchor. If $q=15$, there is just one such anchor, so there are two nonadjacent singleton peers at that anchor because a clique of three in its link would make a four-clique.

Replace the anchor by those two peers to obtain a two-high nine retaining seven from $C$. Its raw cap 55 loses at least five excess contacts at $u$, so it must enlarge to ten. The successor has at most four highs, retains at least six members of $C$, and omits $u$. Its effective cap is at most $5(10-j)+8j+2(6-j)-6=56+j\le60$, a contradiction. This excludes an eight-spoke high. With $c(u)\le7$ for all highs, the effective cap for any maximum ten is at most 62.

## Independence eleven and twelve

For $a=11,12$, every maximum $a$-set chooses at least four highs by the raw caps 73 and 81 at width three. A low $(a-1)$-set would be ordinary local and fail its own floor, so the low independence number is at most $a-2$.

Suppose some high $u$ has a bare low set $C$ of size $a-2$. The set $C$ must enlarge once because it fails its floor. The resulting $(a-1)$-set has at most two highs and also fails its floor, with raw cap 62 at rank ten or 69 at rank eleven. It must then enlarge to a maximum $a$-set. Both steps must be one-for-two swaps that discard a member of $C$ and introduce two highs. Each introduced high sees its discarded low anchor, a bare neighbor of $u$, so it misses $u$. There are four selected highs and only one possible high neighbor for each, since $u$ is one of the two omissions. Each selected high consequently has bare degree at most $a-1$. The maximum set retains $a-4$ bare low neighbors of $u$. Its effective sum is thus at most

$$
5(a-4)+4(a-1)-(a-6),
$$

which is 70 at $a=11$ and 78 at $a=12$. Both fail their floors, proving $c(u)\le a-3$ for every high. At $a=11$ the maximum effective cap is then at most $67+j\le73$. At $a=12$, the cap is $72+2j$, so every maximum twelve chooses all six highs, with equality at 84.

## The saturated ranks twelve and thirteen

At independence thirteen, the raw cap at width three is 89, so a low twelve would be local and fail floor 84. Thus low independence is at most eleven. With this bound, a maximum thirteen at width at most four has effective cap $77+4j\le93$. Every maximum thirteen chooses at least five highs. A twelve-set with at most two highs would therefore be local and have raw cap 76, so there is no such set. A low eleven would then be local and fail floor 74. This lowers low independence to ten, and the maximum thirteen has cap $77+3j$. It must choose all six highs with equality at 95.

At independence twelve, after obtaining the six-high equality above, an eleven-set with at most two highs is ordinary local and has bare sum at most 69. Thus a low ten is ordinary local and fails floor 63, giving low independence at most nine.

In either saturated case $a=12,13$, the highs are independent and each has exactly $a-3$ bare low neighbors. Each high has only bare ordinary neighbors, since an extra low neighbor would miss its whole bare low neighborhood and make a low independent $(a-2)$-set. The zero excess of a maximum $a$-set now forces every low vertex to have at most two ordinary high neighbors. An $(a-1)$-set with at most three highs would be ordinary local and have raw cap 67 or 75. Thus an $(a-2)$-set with at most one high would be ordinary local and have raw cap 54 or 60. Both ranks are impossible under the floors.

Take the bare low neighborhood of any high $u$. It is ordinary local. Any append or one-for-two swap with at most one new high would give the excluded $(a-2)$-set. A pair of new highs cannot share one ordinary unique anchor, since each low anchor sees $u$ and at most one other high, while $u$ sees the whole neighborhood. This ordinary local set has bare sum at most $5(a-3)$, below its floor. Thus neither saturated rank is possible.

## Independence nine

A bare nine at a grade-nine high pays seven excess units, so it must choose at least four highs. Its chosen highs are independent. None of them can also have grade nine, since each has at most two high bare neighbors. With four chosen highs its effective sum is then at most 50, so it chooses all five and the high graph is a bare star. The center of this star cannot appear together with another high in an independent set.

Every low eight meets all six highs, since a missed high could append to make a maximum nine with just one high. A pair of nonadjacent highs with the same sole contact into that low eight could replace their common anchor. Such a pair cannot include a bare star center, and all other highs have grade at most eight. The resulting maximum nine with two highs has bare sum at most 51. Thus the singleton high fibers are cliques. As in the five-high proof, ordinary private low swaps bound the total number $s$ of singleton highs by $\delta=16-q$, where $q$ counts the ordinary unique low outsiders. The incidence ledger gives $r_H+\delta\le14$. Any high with $k\ge2$ contacts gives $r_H\ge k+10-s$, so $k\le4$.

A bare low seven would enlarge to a low eight with at least six old vertices, since $17\cdot7<2\cdot61$ rules out ordinary locality at seven in the low graph. Hence each high has at most six bare low neighbors. This excludes the grade-nine bare star as well, since its leaves would have grade at most seven. Each high can be omitted by a maximum nine. [Avoidability argument](Order67FiveHighViaFloors.md#independence-nine)

Suppose a high $u$ has bare degree eight. Its bare neighborhood $A$ cannot be ordinary local. For a local eight, ordinary incidence gives $D+q=118+E\le120$, where $D\le104$ is its ordinary degree sum, $q\le16$ is its number of ordinary unique outsiders, and $E$ is ordinary excess. The six ordinary excess contacts at $u$ exceed the resulting allowance of two. Enlarge $A$ by one to a maximum nine $I$ retaining at least seven members of $A$. Then $u$ is omitted and pays at least five bare excess contacts.

Write $j$ for the number of chosen highs and $q$ for the bare contacts at $u$ from chosen lows. At most $j$ retained bare neighbors of $u$ are high, so $j+q\ge7$. The effective cap that charges those low contacts is $5(9-j)+6j+2(6-j)-q=57-j-q\le50$. This fails floor 52, so all highs have bare degree at most seven.

Every maximum nine now chooses at least four highs, since the width-three bare cap is 51. It cannot choose all six, since then all its highs have no high bare neighbors and the bare cap is $15+36=51$. For a maximum nine with $j$ chosen highs, let $e_w$ count bare edges from an omitted high $w$ to the chosen highs. Its effective sum is at most

$$
5(9-j)+6j+\sum_{w\in H\setminus I}\min(2,e_w).
$$

This follows by summing the selected lows' full bare degrees, the selected highs' bare low degrees and the chosen-to-omitted high edges that remain after excess. In particular, any omitted high with no bare edges to chosen highs contributes zero to the last term.

Suppose a maximum nine uses five highs and omits $u$. Its five highs are independent, and floor 52 requires at least two bare edges from $u$ to them. Take a high neighbor $v$ of $u$ and a maximum nine avoiding $v$. If this set also omits $u$, it chooses four of the original five highs. The omitted $v$ contributes zero high contacts and $u$ contributes at most two, giving effective cap 51. If it chooses $u$, it omits at least two high neighbors of $u$, so it chooses exactly four highs. The three other chosen highs have no high edges to either omitted high because all five original highs were independent. The only possible high edges to the omitted highs come from $u$, so the cap is again 51. Thus every maximum nine chooses exactly four highs.

Fix one such maximum nine and call its two omitted highs $u,v$. They cover all ordinary edges in the induced high graph. The displayed cap is $49+\min(2,e_u)+\min(2,e_v)$, so both $u$ and $v$ have a bare neighbor among the four chosen highs. Every high belongs to an omitted pair arising from a maximum nine by avoidability. In each such pair both members have a bare neighbor outside the pair, so the high graph has no isolated vertices.

Let $w$ be one of the four chosen highs. An omitted pair containing $w$ must also contain $u$ or $v$. Otherwise at least two of the other chosen highs would be outside the pair, with all their neighbors in $\{u,v\}$ and at least one neighbor each, leaving an uncovered edge. If the pair is $\{w,u\}$, then $w$ must be the sole neighbor of $v$ among the four original chosen highs. At most one choice of $w$ has this property. The pair $\{w,v\}$ likewise works for at most one $w$. The four chosen highs therefore cannot all be omitted by a maximum nine. This contradicts avoidability and excludes independence nine.
