# A strict lower bound at 43 highs

Under the [round-one inputs](../README.md) and the overlap floors, every **reduced noncolourable** host with 43 highs satisfies **2X ≥ 134+E**. This raises the floors at E=20,22,24 to 77,78,79 respectively. No entire high count is excluded.

## Projection and mixed highs

Assume $2X=132+E$, the previous minimum in each of the three excess classes. Of the 195 input records at 43 highs, only 42 have this floor (21, 14 and 7 at $E=20,22,24$ respectively). They all have $a=24$, even $e$ and $E\le e\le D\le E+8$. They require $Q\ge38154$, improved to $Q\ge38198$ when $D\le23$. Here $Q$ is the score in [Proof.md](Proof.md). These input facts are checked by [End76.py](End76.py).

Write $c$ for the number of marked low-high edges and $s$ for the total low degree slack. All lows are active, so $D=e+s+c$. Let $f,g,h$ count highs of marked degrees 5,6,7 respectively. All other highs are pure by reduction. For the number $m$ of marked high-high edges we have

$$
4(5f+4g+h)\le5c,\qquad
5f+6g+7h=2m+c,\qquad
3m\le(f+g+h)^2.
$$

The first follows from [projected rank](../inactive_recurrence/Rank.md) on mixed highs. The last is Turán on the marked graph induced by those highs. In particular $f+g+h\le10$.

Write $P,B,C,N$ for cumulative bare degree counts from ten through thirteen. The [score decomposition](JointLean.md), $P+B+C+N=X$ and $P+f+g+h\le43$ give

$$
Q+29(D+s)\le38794+24(E-20)+72f+48g+22h-4(C+N).
$$

Write $M=f+g+h$. The score and floor require $29c\le60+72f+48g+22h$. By rank, $2(f+g)\le20/3-2M/3$. The degree sum and Turán imply $21M\le2M^2+3c+6f+3g\le2M^2+44-2M$. This fails at each integer $3\le M\le9$. At $M=1,2$ the cut has size at least 5,8 respectively, incompatible with the score requirement. At $M=10$ rank forces $c=8$ and $f=g=0$.

At $M=0$ we have $c=0$. If $D>E$ then $D+s\ge E+2$ by evenness of $e$. The resulting upper bound $Q\le38156-5(E-20)$ would require $E=20$ and $D\ge24$, impossible by the same score bound using $D-E\ge4$. Thus the preceding bounds imply one of two alternatives, checked by splitting on $M$ in `End76.mixed`.

1. $f=g=h=c=0$, $D=e=E$ and $Q+4C\le38214$.
2. $f=g=0$, $h=10$, $c=8$ and $m=31$.

## The ten mixed highs

In case 2 take a mixed high $v$ with no marked edge to the lows, which exists since $c=8$. Its seven marked neighbours form a set $S$ within the ten mixed highs. The marked link on $S$ is triangle-free and nonbipartite by [the rank argument](MiddleAudit.md). It has at most ten edges. Indeed a shortest odd cycle of length seven has no chord, and a five-cycle allows at most two neighbours on it per further vertex plus at most one edge between those two vertices.

In the induced marked graph on the ten, count the seven edges at $v$, the at most ten inside $S$ and the edges incident to the remaining two vertices, at most seven each. The sum of the caps is 31, forcing equality everywhere and no overlap. Thus the two remaining vertices are nonadjacent in the marked graph, have no marked edge to the lows and each sees all of $S$. Together with $v$ they form a marked-independent triple.

For $x\in S$, suppose $x$ has at most one marked low neighbour. Its marked link is bipartite. One side consists of the triple and the possible low neighbour, since the triple has no marked crossings. The other side consists of its neighbours within $S$, independent by triangle-freeness on $S$. This contradicts the rank condition. Every member of $S$ therefore uses at least two crossings, impossible since $14>8$.

## The pure exterior

In case 1 we have $s=0$, so every low has degree 13. Since $e=E$ and $c=0$, every marked edge at a low is critical in the union. Choose a minimal witness. It spans all 24 active vertices by the order bound. It contains a vertex of degree ten by the [critical transfer](../critical_transfer/Frontier.md), hence so does the union at degree at least ten. Since $E\le24$ and every critical degree is at least eight, some active vertex has critical degree eight. Choose one. It has weight 18 and five bare neighbours. Delete it. Every minimal witness in the remainder would already be a witness of the original marked graph, using at least 24 active vertices. Only 23 remain, so the inherited marked graph now has a good colouring.

The remaining score is at least 37224 by the one-deletion overlap comparison in [deletion.py](deletion.py). The total weight falls by 36. The deleted vertex and all its active neighbours had weight at most 18, so their penalty was zero. Each bare high neighbour loses two weight units. Its penalty decrease is at most ten, or at most fourteen when its bare degree is at least twelve. Thus the total saving is at most $50+4C$. Consequently the remaining score is at most

$$
Q-58\cdot18+50+4C\le38214-1044+50=37220,
$$

a contradiction.

## Replay

Use the raw 147,876-row output of [Harvest.py](Harvest.py) as the argument to the Python script, before applying the present cut.

```sh
python3 -B End76.py "$d/input.csv"
lean End76.lean
```

[End76.lean](End76.lean) checks the three arithmetic steps `mixed`, `equality` and `deletion` in `Erdos151.Order67.Integration.End76`. Their dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. The input table, graph arguments, Turán and rank applications, overlap floors and graph-to-score bridge remain external in this proof.
