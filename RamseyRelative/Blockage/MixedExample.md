# A mixed star need not give a companion on its own side

The independent neighbourhoods in the [exact pair test](../Alternating/Pair.md)
are called stars. In each example here blue has **exactly one** star
$Y$ avoiding $p$. It uses a missing cross pair. Nevertheless blue
admits no adjacent or nonadjacent replacement preserving $H-v$.
At cap seven $Y$ even meets the common guard maximum. Thus a proof
for the mixed case needs more than the existence of this kind of star
on a fixed sign.

Red admits an adjacent pair in both examples. These are distinct
from the [simultaneous obstruction](Search.md) where all stars
contain $p$.

## Specification and finite certificate

Use the two tables of larger neighbours in
[mixed_example.py](mixed_example.py), indexed by $b=6,7$.
There are $n=14,17$ rows respectively, starting at vertex $0$.
The guards $E$ are $n,\ldots,n+b-1$, with $p=n+b$ and $v=p+1$.
The table gives every bare edge except those joining $p$ to
$E\cup\{v\}$. Add red edges $03,12,0v,1v$ and blue edges
$02,13,2v,3v$ where $ij$ denotes the pair of vertices $i,j$.
The only triangles are the four root triangles, so the host is
K₄-free, the specified bare edges are bare, and the signing is good.
Both sides have the common degree-three root, with every other
vertex of degree at least four.

The following small exhaustive check certifies the cap $C=b+1$
and uniqueness of $Y$. Start with the empty set. At vertex $i$
retain each set so far and also append the set with $i$ added if
it misses all earlier neighbours of $i$. Splitting by the last
vertex proves that this enumerates every independent set exactly
once. First apply the rule to the bare graph and discard sets
containing a triangle of the host. This gives 4,517 and 13,698
safe sets with maxima seven and eight respectively, witnessed
by $E\cup\{v\}$. Then use $K=H-v$ on each side. Retain as stars
the independent sets meeting every member of the $C$-list.

| $C$ | Sign | Independent sets of $K$ | Size $C$ | Size $b$ | Stars | Missing $p$ |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 7 | Red | 2394 | 21 | 221 | 686 | 223 |
| 7 | Blue | 2461 | 31 | 250 | 73 | 1 |
| 8 | Red | 7439 | 32 | 402 | 636 | 84 |
| 8 | Blue | 7419 | 35 | 397 | 324 | 1 |

Two stars through $p$ cannot form an adjacent pair, and their
union misses $E$, so they cannot form a nonadjacent pair either.
The following proofs deal with pairs using $Y$. The replay also
checks every such pair directly.

## Cap seven

Here $p=20$ and $Y=\{0,3,4,10,18,19\}$. The unique private
sets at $0,3$ in [Mixed §1](Mixed.md) are respectively
$\{p,0,1,8,9,11,13\}$ and $\{p,2,3,5,6,7,12\}$.
Both are lower private sets. Repeating $Y$ fails the nonadjacent
test since the six-set $\{6,11,14,15,16,17\}$ avoids it.

Suppose the other star $X$ contains $p$, so it misses all guards.
The seven-set $\{0,3,10,15,16,18,19\}$ forces $X$ to contain
one of $0,3,10$, hence to intersect $Y$. This rules out an
adjacent pair. For a nonadjacent pair, $X$ must meet the two
maxima below and also the four six-sets avoiding $Y$. The right
column removes the guards.

| Independent set | Contacts available to $X$ |
| --- | --- |
| $0,3,10,15,16,18,19$ | $0,3,10$ |
| $1,2,12,14,17,18,19$ | $1,2,12$ |
| $2,5,12,13,14,17$ | $2,5,12,13$ |
| $2,5,6,14,15,17$ | $2,5,6$ |
| $1,11,13,14,16,17$ | $1,11,13$ |
| $6,11,14,15,16,17$ | $6,11$ |

If $6\in X$, it excludes $10,13$. The first row requires $0$
or $3$. Vertex $0$ excludes $2,5,12$ in the third row, and $3$
excludes $1,11$ in the fifth row. Both choices fail. Thus $6$
is absent and the last row forces $11$. It excludes $2,3$.
The first row now requires $0$ or $10$. The fourth row requires
$5$, excluding $0$. Vertex $10$ excludes $1,12$, leaving the
second row empty.

Red has the disjoint stars $\{5,9\}$ and $\{0,p\}$.

## Cap eight

Now $p=24$ and $Y=\{1,2,6,13,14\}$. The unique private sets
at $1,2$ are $\{p,1,5,7,10,11,15,16\}$ and
$\{p,2,3,4,8,9,12,16\}$. The first is upper and the second
lower. This time every star misses $E$, ruling out all
nonadjacent pairs.

If a star through $p$ were disjoint from $Y$, it would have
to hit these three maxima outside $E\cup Y$.

| Independent set | Contacts outside $E\cup Y$ |
| --- | --- |
| $1,2,7,17,20,21,22,23$ | $7$ |
| $1,2,6,8,15,17,20,22$ | $8,15$ |
| $0,3,8,9,13,18,19,22$ | $0,3,8,9$ |

Vertex $7$ excludes $8$, forcing $15$. Together $7,15$ exclude
all four contacts in the last row. This completes the blue
obstruction. Red has the disjoint stars $\{6,11,12\}$ and
$\{0,1,p\}$.

## A limitation of moving the contacts

Both examples also defeat the particular row augmentation of
[Mixed §3](Mixed.md) on blue. At cap seven the only member of
$Y\setminus W$ that can be added to an opposite row is $10$,
but $\{6,12,14,17,18\}$ is an independent exterior $(b-1)$-set
missing both opposite rows and $10$. At cap eight the only
available member is $6$ and a witness is $\{8,9,11,13,19,22\}$.
This calculation concerns that specific change of the old edges.
