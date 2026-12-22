# Seven highs at ordinary independence ten through thirteen

Let $G$ be a $K_4$-free graph on 67 vertices with no safe fourteen-set and exactly seven high vertices. Write $a=\alpha(G)$, $b(u)$ for the bare degree of a high $u$, and $c(u)$ for its number of bare low neighbors. An independent set of rank $r$ choosing $j$ highs has raw bare sum at most $5(r-j)+aj$. An ordinary local set of rank nine through thirteen has effective floor $52,63,74,84,95$, respectively. Every maximum independent set is ordinary local. A failure of locality gives an independent set one larger, introducing at most two vertices and discarding at most one. [Verified floors and terminology](Order67SixHighViaFloors.md) · [Checked enlargement](Order67OrdinaryEnlargement.lean)

If all highs have at most $c$ bare low neighbors, then an independent set of rank $r$ choosing $j$ highs has effective sum at most $5(r-j)+cj+2(7-j)$. When it omits a high $u$ and retains $q$ bare low neighbors of $u$, this cap drops by $q$. If several omitted highs have retained bare low neighbors, the bound charges their total. The raw sum also loses at least $q-2$ through excess at $u$ alone. [Checked contact inequality](Order67BarePacking.lean)

## Independence ten

Every maximum ten chooses at least three highs by the raw cap 60 at width two. A low nine would be local because one enlargement could introduce at most two highs, so it would fail floor 52. Hence low independence is at most eight and $c(u)\le8$ for every high.

Suppose $C$ consists of eight bare low neighbors of a high $u$. Every low eight retaining at least seven vertices of $C$ sees all seven highs. Otherwise a missed high appends to a one-high nine of raw sum at most 50. This has a successor ten of width exactly three retaining at least six from $C$. The successor omits $u$, and the raw cap 65 loses at least four through centered excess, below floor 63.

Apply this to $C$. If $q$ is the number of ordinarily unique low outsiders and $r_H$ the number of ordinary contacts to highs, then $r_H\le q\le16$. The low incidence count is at least $104-q$, and the total ordinary degree sum is at most 104. The center supplies eight contacts and each of its six peers supplies one or more, so $r_H\ge14$. Since the peers use at most eight contacts, at least four have a sole contact in $C$.

Two nonadjacent highs with the same sole contact could replace their common anchor to make a two-high nine retaining seven vertices of $C$. The raw cap 55 loses at least five at $u$. This set would enlarge again to a maximum ten of width at most four retaining at least six vertices of $C$. Its effective cap with $c\le8$ would be $58+j\le62$. Consequently the singleton high fibers are cliques. Each ordinary private low fiber is also a clique. Replacing an anchor by any member of its private low fiber gives an eight retaining seven vertices of $C$, so all the highs with that anchor as their sole contact must see the replacement. The union of the two fibers is a clique in the anchor link and has at most two vertices. Thus there are at most $16-q\le2$ highs with a sole contact, contradicting the four singleton peers. This proves $c\le7$.

Every maximum ten now has effective cap 64, with at most one bare contact from selected lows to omitted highs. If $b(w)=10$, its entire bare neighborhood would itself be maximum and contain all of its $c(w)\ge4$ bare low neighbors, since there are at most six high peers. The cap excludes this, giving $b\le9$.

If $u$ has seven bare low neighbors $C$, the low graph admits an enlargement of $C$ to a low eight retaining at least six of them. An ordinary local low seven would have $17\cdot7\ge2\cdot60$ by the degree and private-fiber count. The new low eight is also nonlocal in the full graph because $u$ sees at least six of it and contributes at least four ordinary excess units, above the allowance of two at rank eight. Its successor nine chooses at most two highs and retains at least five vertices of $C$. Its raw cap 53 loses at least three at $u$, so it must enlarge again. The resulting maximum ten retains at least four bare low neighbors of $u$, contradicting the one-contact allowance. Thus $c\le6$. The maximum-ten cap becomes $64-j\le61$, contradicting floor 63.

## Independence eleven through thirteen

Every maximum $a$-set chooses at least four highs by the raw caps 73, 81 and 89 at width three. A low $(a-1)$-set would therefore be ordinary local and fail its floor. This bounds low independence and all bare low degrees by $a-2$.

If a high $u$ has $a-2$ bare lows $C$, the low set itself fails its floor. Its successor of rank $a-1$ chooses at most two highs and has raw cap $7a-15$, also below its floor. This forces a maximum $a$-set of width $j\le4$ retaining at least $a-4$ members of $C$. The center is omitted, so with $c\le a-2$ the effective cap is $4a+18+(a-9)j$, at most 70, 78 and 86 respectively. These are below the maximum floors and give $c\le a-3$.

If $b(u)=a$, its bare neighborhood is a maximum $a$-set omitting $u$. It chooses $j\le6$ highs and retains all $c(u)\ge a-6$ bare low neighbors. Its effective cap with $c\le a-3$ is $5a+14+(a-10)j-c(u)$, at most 70, 80 and 90. Thus $b\le a-1$.

Suppose $u$ has $a-3$ bare lows $C$. At $a=11$, the eight-set $C$ is nonlocal because $u$ produces six ordinary excess units and the allowance at eight is two. At $a=12,13$, the low set fails its effective floor. Its successor of rank $a-2$ chooses at most two highs and retains at least $a-4$ members of $C$. With $b\le a-1$, the raw cap minus centered excess is at most 50, 56 and 62. It therefore enlarges again. The rank-$(a-1)$ successor chooses $j\le4$ highs and retains at least $a-5$ members of $C$. The effective cap is $4a+14+(a-10)j$, at most 62, 70 and 78. The next successor is maximum, with $j\le6$ and at least $a-6$ retained members of $C$. Its effective cap is $4a+20+(a-10)j$, at most 70, 80 and 90. Every successor retains bare neighbors of $u$ and omits $u$. The final contradiction proves $c\le a-4$.

The maximum-set cap is now $5a+14+(a-11)j$, at most 69, 81 and 93 for $j\le7$. These fail the floors 74, 84 and 95 in all cases.
