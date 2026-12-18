# The remaining first deletions at 33 original highs

Write J for all marked edges on the active set. A vertex is common if it
belongs to every minimal witness. Call an active vertex exceptional if
some witness omits it. Thus a first deletion at a common vertex ends the
process, while an exceptional choice leaves a nonempty union.

**Consequence of the 24-excess bound.** Every minimal witness spans all
but at most one active vertex. Every pair of distinct active vertices
makes the marked restriction colourable on deletion, whether adjacent
or nonadjacent.

Indeed a first deletion leaving a nonempty support loses at least eight
excess by Upper32. The surviving induced excess is at most 16. A second
nonterminal deletion of a live vertex is impossible because the minimum
surviving excess is 14. Moreover, the first deletion lost only the selected
vertex. Two or more disappearances would have cost at least 14, leaving
at most ten excess. Thus every other active vertex is still available for
the second deletion. A witness missing two would survive both, proving the
claim.

More precisely, at an exceptional x put p=deg_J(x)−8. The remaining J is
exactly the old induced graph minus x, with excess e−8−2p. Its order a−1
is at least 24 and it cannot be 24, since its excess would have to be at
least 20. Apply 2(e−8−2p)>a−1 and evenness. These are the only options.

| e | p | a | Survivor excess |
|---:|---:|---|---:|
| 22 | 0 | 26–28 | 14 |
| 24 | 0 | 26–32 | 16 |
| 24 | 1 | 26–28 | 14 |

Thus all choices terminate at e≤20, and outside the shown ranges.
For e≤24 the excess E in R may give smaller ranges by the same argument,
using an upper bound for the residual excess if further union edges vanish.

Let B denote the exceptional set and C its complement in A. The light and
nine designations from upper/Collapse.md must all end in C. Otherwise the
recipient would be an exceptional deletion forcing at least two losses.
In particular no exceptional vertex has a light neighbour, and every
light exceptional vertex has eight common nonlight neighbours. Count
designations using the capacities at common vertices. This gives
$$
 8a-4e\le 8|C|+e-\sum_{x\in B}p_x,
 \qquad 8|B|+\sum_{x\in B}p_x\le5e.
$$
Consequently at least a−13 common choices exist at e=22 and at least
a−15 at e=24. These can be used simultaneously as separate comparisons.
Within either row with survivor excess 14, every witness omitting the
chosen vertex spans that entire survivor by the same deletion argument.
The choice of colouring on each such survivor remains independent of the
choices on every other one.

## Order 25 is automatic outside a=24 at 33 original highs

If a≥25 and some witness had order 24, its 106 edges give excess at
least 20. The only possible larger support has a=25 by the pair
argument. Its extra active vertex contributes at least eight incident
edges into that witness support. The induced excess is then at least
20+16−8=28, impossible. Equivalently apply the eight-edge cut directly
between a 24-witness and the extra active vertices. The same contradiction
uses E alone. Therefore for a>24 use **m=25 at every deletion**.
A signing reduction preserves the full witness family, so this also holds
in any signed successor of this particular original host. In particular
a successor with 43 highs is possible only from a=24, e∈{20,22,24}.

This conditional result says nothing about a universal order-25 floor
for hosts beginning at other high counts. At a=24 the known input is
still the 106-edge minimum.
