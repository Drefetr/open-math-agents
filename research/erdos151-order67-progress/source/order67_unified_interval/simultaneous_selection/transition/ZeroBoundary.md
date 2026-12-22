# Original degree costs with zero signed boundary

Use the minimum signing of Canonical.md, prior to diameter completion.
Suppose that no marked edge crosses from the active set A to its
complement O **in this signing**. By Cut.md all vertices of O are now
pure. This includes the case where the original boundary has at most
four marked edges. The argument permits altered edges both crossing
the cut and within A.

Use original degrees b₀,h₀ and signed bare degree b. Define the
following function on original degrees.
\[
 u=
 \begin{cases}
 b_0+\lfloor h_0/2\rfloor & h_0\le4,\\
 b_0+3 & h_0=5,\\
 \min(10,b_0+h_0-2) & h_0\ge6.
 \end{cases}
\]
Write M for the number of original highs with h₀>0 and u≥10, and
F for the number with (b₀,h₀) equal to (8,5) or (9,4). Let H₀ be
the set of original highs. The following bounds apply simultaneously.

\[
 X_0+M+F\ \ge\ \sum_{H_0}(u-9)_+\ \ge\ Y_a,
 \qquad \sum_{H_0}(b-9)_+\ \ge\ Y_a.
\]

| a | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Yₐ |66|65|66|67|68|69|71|72|74|75|77|
| cₐ |−20|−80|−28|24|76|128|180|232|342|394|446|

For example, the original excess must be at least 65−2M.
Let N₆₇ count original vertices with bare degree six or seven and Nⱼ
count original bare degrees at least j for j=11,13. The stronger
degree score uses ψ(i)=58i−θ(i) from Selection.md.

\[
 22X_0-48N_{67}
 \ \ge\ 44(N_{11}+N_{13})-48N_{67}
 \ \ge\ \sum_{O}\big(\psi(u)-574-48[b_0\ge6]\big)
 \ \ge\ c_a.
\]

## Proof

At a vertex in O the minimum-sign rules give b≤u except possibly
when h₀≥6, b=11, p≥4 and n=2. Then u=10. Count these exceptions by t.
Each has a retained chord joining a positive to a negative neighbour,
as proved in Canonical.md. Both endpoints are active, since all retained
marked edges are internal to A. Thus each exception forces distinct
positive and negative crossing incidences. With e₀,e the original and
signed induced marked excesses, and D₀,D the corresponding shortfalls,
\[
 t\le\min(D-e, D_0-D,\lfloor(D_0-e_0)/2\rfloor).
\]
Indeed D−e counts the final active degree slack, including every
negative crossing incidence. Positive crossing incidences are included
in D₀−D. The original boundary has at most D₀−e₀ marked edges.
In particular if the original boundary is empty, no original low
can reach signed bare degree eleven.

The active contribution to the deletion score Q is
522a−29(2D−e). A pure vertex contributes ψ(b), at most ψ(u) except
for an increase of 48 at each exception. Thus
\[
 \sum_O (\psi(u)-574-48[b_0\ge6])
 \ge 29\cdot1336-L+29(2D-e)-48t-522a-622\cdot33-574(34-a).
\]
Here L is the order-24 loss of Selection.md at a,E,D. Exactly the same
bound holds if u is replaced by b just on H₀. Minimize the right side
using Open33.csv, E≥16 by No14.md, E≤D≤D₀ and even E≤e≤min(e₀,D).
The minima are the displayed cₐ. Original lows have u≤10 and hence
contribute nonpositively on the left. Use
ψ(i)≤min(526+48(i−9)₊,534+44(i−9)₊) on the 33 original highs to get
both Yₐ bounds. The remaining inequalities follow pointwise from the
definition of u. Run `python3 -B ZeroBoundary.py` for the local
arithmetic and the complete minimization.
