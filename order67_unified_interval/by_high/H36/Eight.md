# Direct exclusion of the eight failed final prices

This is a second argument for the old $K=8,9$ cases, independent of all
incidence prices. Work at $(a,E,D,e,j)=(31,24,24,24,1)$. The
[order and exterior checks](README.md) give only pure highs, all lows
saturated and the entire marked graph equal to an edge-minimal
noncolourable witness. Thus every marked edge is in at least two
triangles. Otherwise one can extend a good colouring of its deletion.
Every position of a marked link therefore has link degree at least two.

Let $y$ be a pure twelve, with independent neighbourhood $F$. Suppose
there are three positive outsiders with no bare contact into $F$ (the
zeros), and at least eight distinct anchors in $F$ each with two positive
outsiders whose only bare contact into $F$ is at that anchor (doubles).
A private option with $z=3$ and $k\ge8$ implies these conditions, since
$k$ is a lower bound and the dominance reduction can only decrease it.
Choose eight such groups. The two users within a group are nonadjacent
since both have bare edges to its anchor.

## Counting the link of a zero

The [three-zero argument](../../inactive_recurrence/round5/README.md#the-three-zero-charge)
gives a triangle of zeros. Indeed each pair must conflict in order to
prevent insertion into $F$. Thus they are adjacent. All three edges
are then marked and each pair needs a witness in $F$. No witness can
serve two pairs by $K_4$-freeness.

For each group, choose one conflict of each zero with a user of that
group. In its absence the zero and both users could replace the anchor
and make a safe fourteen. The triple is triangle-free, and each conflict
is a bare edge or a triangle through a retained anchor. Exactly one user
is chosen twice and its partner once, since a user seeing all three
zeros makes a four-clique. The twice chosen user's two edges to zeros
are marked. At each of the two zeros this user therefore sees a witness
in $F$ and the other zero.

At zero $i$, let $r_i$ count the groups for which its chosen user was
chosen twice. Then $\sum_i r_i=16$. The zero has as positive neighbours
the other two zeros, two distinct witnesses and eight chosen users.
Hence $t_i\le1$ for the number of pure neighbours. Write $h_i,R_i$
for its marked and internal bare degrees, so $h_i+R_i+t_i=13$.
At least $m_i=\max(0,8-r_i-R_i)$ of its once chosen users have marked
edges to it. Its marked link size $l_i$ satisfies

$$
 l_i\ge\max\{h_i,\ 3+2r_i+m_i+\lceil m_i/2\rceil\}.
$$

In fact the other two zeros and their witnesses with $i$ give three
edges in the link. The twice chosen users give two additional edges
each. Each of the $m_i$ users has its own edge to a retained witness,
and needs another incidence by the minimum link degree. None of the
edges counted earlier meets those users except the specified witness
edges. Each further edge gives at most two such incidences.

## Local upper bound

The doubled contact floor at a saturated active is 186. A marked middle
of degree $h$ contributes at most $25-h$ before closures, since its
bare degree is $13-h$. In particular the other two zeros improve the
usual bound of 17. The internal bare middles contribute at most eight
each, pure middles at most 24 each. Triangle closures at the start
remove two per link edge, so

$$
 2l_i\le17h_i+8R_i+24t_i-186-\sum_{j\ne i}(h_j-8).
$$

[Eight.py](Eight.py) checks all $6^3$ ordered degree triples at
$8\le h_i\le13$, allowing each zero its own best $t_i$ and $r_i$.
Only $(12,12,12)$ passes even separately. Each $r_i$ is then at most
four, giving **at most 12 repeated contacts against 16 required**.

This rules out $K=8,9$ at every $X$ in this branch. In particular
it covers all eight combinations from the former proof at
$X\in\{95,97,98,99\}$. The [new final prices](Final.csv) still test
both cases in full, and do not use this argument.
