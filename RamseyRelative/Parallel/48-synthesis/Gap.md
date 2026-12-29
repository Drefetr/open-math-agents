# A four-point extension at one unit of independence

This is a direct verification of [39, Balanced §§1–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md), with an independent Lean implementation of the local two-to-six replacement. Write $M(q)=M_3(q)$. All graphs are simple. No numerical Ramsey values or consecutive-gap assumption enter.

## The replacement

Let $Q$ be triangle-free, $\alpha(Q)\le q$. Expose an edge $cd$ and set $K=Q-\{c,d\}$, $C=N_Q(c)-\{d\}$ and $D=N_Q(d)-\{c\}$. Take $z,w\in C\cup D$ with
$$
 R=N_K(z)\setminus(C\cup D),\qquad S=N_K(w)\setminus(C\cup D),
 \qquad R\cap S=\varnothing .
$$
Install the six-cycle in order $0,2,3,1,4,5,0$ and chord $01$, giving the sites in numerical order rows $R,S,C,D,C,D$ into $K$. Each row is independent and adjacent rows are disjoint. Hence there is no triangle.

For an independent $I$ of $K$, count sites selectable with $I$.

* If $I$ meets both $C,D$, only sites 0 and 1 remain, giving at most one.
* If $I$ meets just one, it can gain the other endpoint in $Q$. The available sites give at most two by the disjoint edges $13,05$ when $C$ is met, and $02,14$ when $D$ is met.
* If $I$ meets neither, it can gain an endpoint. If it meets both $R,S$, edges $23,45$ limit it to two sites. Otherwise, say it misses $R$. It can gain $z$ **and** the endpoint not adjacent to $z$. Indeed $z$ is outside $I$, all its neighbours there are excluded, and $z$ sees exactly one endpoint. Use $w$ for a miss of $S$. At most three sites are selectable by $01,23,45$.

Thus order increases by four at cap $q+1$. In [Four.lean](Four.lean), $Q$ is written as the graph on the disjoint sum of the exterior and two Boolean labels with the edge between them, with arbitrary endpoint rows. The local hypotheses are exactly those of this argument. The theorem **four_more** constructs a simple triangle-free output with that cap and **order** proves the count. These theorems import 47's Assembly through the temporary replay in [four.sh](four.sh).

## Finding the input and iterating

A four-cycle in $Q$ supplies $cd$ and the other two points. They are adjacent, so have no common neighbour. If there is no four-cycle but some $c$ has degree at least three, take $d,z,w$ to be different neighbours. A second common neighbour of $z,w$ besides $c$ is impossible. The output has a four-cycle and is eligible again.

For $q\ge3$ a graph of order $M(q)$ always has such a choice. The ordinary matching construction in [Live §1](../../Traces/Live.md) with a disjoint edge adds three points while increasing independence by at most one. Starting from an edge gives $M(q)\ge3q-1>5q/2$. A triangle-free graph of maximum degree two has independence at least two fifths of its order by its path and cycle decomposition. This proves
$$
                      M(q+1)\ge M(q)+4\qquad(q\ge3).
$$
In particular the abstract obstruction of [Critical](../../Folding/Critical.md) is discharged in this range. Given **any** triangle-free $H$ of cap $C\ge4$ with a vertex of degree at most two, remove its closed neighbourhood. At most three vertices were lost and the remainder has cap $C-1$. The displayed bound gives an unrestricted comparison of order $|H|+1$. It does not require the smaller graph itself to have a suitable edge or retain the exterior.

## The two-block statement

I also checked the additional step of 39 needed for [Six](Six.md) and [Bridge](Bridge.md). For $1\le p\le q$, $q\ge3$, minimize edge count in extremizers $P,Q$ of caps $p,q$. Remove edges' endpoints $a,b$ and $c,d$ respectively as above, with rows $A,B$ and $C,D$. Each edge is independence-critical, so in the first exterior there are $p-1$ independent points $x_i$ outside $A\cup B$, and in the second $p-1$ independent $y_i$ outside $C\cup D$. Indeed deleting an edge creates a larger independent set containing its endpoints. Match $x_i y_i$ and add independent points $f_i$ each seeing the original exterior neighbours of the two mates. This part is triangle-free. Any selected $f_i$ can be replaced by an unused mate if the matching edges are then forgotten.

Use the same sites, no contacts to the $f_i$, and rows
$$
 A\cup R,\ B\cup S,\ C\cup X_S,\ D\cup X_R,\ A\cup C,\ B\cup D,
 \qquad X_T=\{x_i:y_i\in T\}.
$$
No row contains a matched edge, and adjacent rows are disjoint by the anchor exclusions and $R\cap S=\varnothing$. A singleton misses an endpoint row, and each of $03,04,12,15,24,25,34,35$ misses one from each block. Replacing selected $f_i$ never spoils these misses. For triple $034$ keep $R$ missed by replacing with $x_i$ whenever $y_i\in R$, possible because site 3 excludes $X_R$. Add $a$ and the two points in $Q$ from the first proof. For $125$ site 2 allows the symmetric refill keeping $S$ missed, and one adds $b$ and two points in $Q$. These are the only independent triples. Counting four removed endpoints, six sites and $p-1$ matches, then iterating the first replacement, gives
$$
 M(p+q+j)\ge M(p)+M(q)+p+1+4j\quad(j\ge0).
$$
The extremal choice, iteration and two-block argument are paper proofs. The ten examples in [Replay.txt](Replay.txt) exercise both choices of $z,w$ and the redirected refills.
