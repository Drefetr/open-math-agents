# If both signs have a mixed star

[Search](Search.md) exhibits simultaneous failure because neither
side has any star avoiding $p$. Here we isolate a different case.
Assume **both** signs have a star avoiding $p$ and meeting both
shores. We give a common test in which only one lower boundary
pattern can remain when all exterior edges and contacts are bare.

Write $H,\bar H$ for the two signs. A star is an independent set
off $v$ meeting every independent $C$-set off $v$ on its sign.
Every mixed star uses a missing pair within $W$. Pairs from
opposite signs have exactly one common vertex, so write
$$
 S=\{a,c\}\cup L \quad(H),\qquad
 T=\{a,c'\}\cup M \quad(\bar H).
$$
Here $a,a'$ are one shore, $c,c'$ the other, and $L,M$ lie in
the common exterior $P$. Write $A_w=N_H(w)\cap P$, $E=A_p$,
$J=H[P]$ and use bars for the other sign.

## 1. A common residue at size C−3

Try $U=\{a\}\cup L\cup M$ on $H$, assuming it is independent there.
If it hits all independent $C$-sets off $v$, use $U$ and the
disjoint star $\{p,c,c'\}$ for two adjacent new vertices.
The second is a star because any maximum off $v,p$ must use both
shores, by safe insertion of $v$.

**Exact misses.** Any independent $C$-set $Z$ of $H-v$ missing
$U$ meets $S$ at $c$ alone. It cannot take $a'$ because $a'c$
is retained. It therefore contains $p$ by the preceding observation.
It is exactly one of

* $\{p,c\}\cup I$ with $|I|=C-2$, or
* $\{p,c,c'\}\cup I$ with $|I|=C-3$,

where $I$ is independent in $J$ and avoids $L\cup M$ and the
exterior rows of the displayed vertices. Conversely each such
choice really is a miss. A set of the first type necessarily
contains an edge on the **opposite** sign, since otherwise it
misses $T$ there. This edge must involve the exterior.

In particular, when all edges in $P$ and between $P$ and the
five-point boundary are bare, the first type is impossible.
The independence of $U$ then agrees on both signs. For either
choice of the output sign the entire remaining test is the **same**
family
$$
 \{I\subseteq P: |I|=C-3,\ I\text{ independent in }J,\quad
 I\cap(E\cup A_c\cup A_{c'}\cup L\cup M)=\varnothing\}.
$$
The lower sets here are simultaneously private at $c$ for $S$
and at $c'$ for $T$. It suffices more generally to have the relevant
upper-trace inclusions in the two directions and equality of these
lower families. The labels of the sets matter.

## 2. Completing the pure star

For any independent $X\subseteq P\setminus N_H(U)$ meeting all
the residual traces above, $U\cup X$ works on $H$. Conversely
this hitting condition is necessary to enlarge $U$ using exterior
vertices alone. A direct choice is
$$
                    X=A_{a'}\setminus N_H(U).
$$
It is independent by triangle-freeness. For any lower miss avoiding
this $X$, either all its $A_{a'}$ contacts are obstructed by $U$,
with at least one such contact, or its trace contains a point of
$\bar A_{a'}\cap\bar A_c$. Indeed in the absence of a contact,
try adjoining $a'$ to the missed set. The only new edge of $H$
is $a'c$, which is marked. There is no new bare violation, so
the cap forces a triangle through that edge, with the other two
edges of the opposite sign. Its third vertex cannot be $p$ or $c'$.

In the bare case the latter alternative is impossible. In fact
every lower miss has exterior contacts with both $a,a'$ by
safely adjoining each in turn if it had no contact. Thus, for
example, if $U$ is independent and $A_{a'}$ has no edges to
$U$, both signs admit an adjacent repair. There is no rank or
order condition in this implication.

## 3. Trimming and the price of trimming

On $H$ alone one can discard $M\cap\bar E$ when using the
opposite star to exclude upper traces. Any upper miss independent
on $\bar H$ contains $p$ and hence avoids $\bar E$ automatically.
All tests use the resulting smaller $U$ and should be recomputed.
If also discarding $L\cap E$, a new possibility must be checked.
An off-$p$ miss must use $a',c'$ and must meet the discarded
$L\cap E$ by the original star. Its exterior size is $C-2$.
Through $p$ the original contact with $S$ can still only be $c$.
Consequently the two through-$p$ tests and this additional
off-$p$ test are exact after double trimming. The row enlargement
of §2 can again be used on the smaller independent set.

## 4. Controls

[joint.py](joint.py) takes the two graph families and induced
restrictions of [Mixed §5](Mixed.md) and all pairs of opposite
mixed stars on each. Each orientation counts once. The last two
columns use the doubly trimmed variant, explicitly rechecking
the off-$p$ sets. Counts can include repairs already available
in other ways.

| Extra centres | Star pairs | Independent $U$ | Direct success | With row | Trim independent | Trim with row |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| No | 11,502 | 17,760 | 16,740 | 17,340 | 22,620 | 22,620 |
| Yes | 155,680 | 169,400 | 167,858 | 168,704 | 223,776 | 223,660 |

The bare case has 1,020 oriented direct failures with lower
witnesses and none with upper witnesses. With extra centres there
are 1,542 with lower witnesses and 480 with upper witnesses. These
counts can overlap. They do not establish the universal statement
under a nonempty mixed-star hypothesis.
