# Refinements of the live deletion proof

Use the states and successor estimates in [LiveDeletion.md](LiveDeletion.md), with the stronger comparison bounds from [Order67LowerOverlap.md](Order67LowerOverlap.md). Write e for the internal marked excess on the current live set. Edge labels are inherited from the original graph.

## Weighted recursion at 28 and 29 highs

Compile LiveDeletion.cpp with `-DULTRA -DWEIGHTED`. Set K=29. Assign θ the values 6, 16, 30 and 44 at bare degrees 10, 11, 12 and 13 respectively, and zero elsewhere. Using residual bare degrees, put

    Q(R) = K P(R) − Σ_{v∈R} θ(b_R(v)).

A live x has zero weight θ. It has 5−y remaining bare neighbours and θ has largest increment 14. Therefore

    Q(R) − Q(R∖{x}) ≥ K(36−4y+2q) − 14(5−y).

This gives the function `cost` after shifting by 52K at each deletion.

At terminal order n=67−j, put h(i)=2Ki−θ(i) and f(i)=2(i²+T₁₂(n−1−i))−ni. For each nonnegative rational a/b tried, with b>0, take the minimum k of b h(i)+a f(i) over degrees 0 through 13. In either painted comparison the sum of f is nonpositive, so the sum of h is at least ⌈nk/b⌉. Take the largest such integer r. Averaging the two inequalities gives Q(R)≥r because each comparison degree is at least the residual bare degree and the two edge counts sum to at most P(R)/2. This justifies `terminalLoss[j]`. Only positive numerators can improve r, which starts at zero, and the final r is checked positive.

The earlier induction with this choice of potential proves that a row (t,e,D,L) satisfies
\[
29W' - \sum_v\theta(b_v)+L\ge29\cdot1336.
\]
Tripling gives the exact integer scores in Order67Lower.py. At 28 highs the e slices are 8–22, 24–38, 40–54 and 56–102. The separate excess test uses the full marked excess to justify the upper cutoff before applying these rows.

## Extra forced losses at 29 highs

Use `-DULTRA -DNINE`, with the unweighted potential unless otherwise indicated. Let J be the original marked graph induced on the current live set. If y has degree nine in J, there are at least four neighbours x whose deletion forces y to stop being live.

Indeed, if there is even one deletion of a neighbour leaving y live, then all its eight remaining neighbours occur in the critical graph witnessing this, with all eight spokes. In that critical graph the link has minimum degree at least two by the two-triangle property of critical edges. No bipartition of the link leaves at most one uncut edge by `Critical.not_near` in Order67G11ActiveFourBridge. Both properties persist on adding edges. The full induced eight-link is triangle-free, so it has one of the seven codes of `Eight.cover8` in Order67G11CoreEight. Reinsert the removed neighbour at position 8. Its attachment to the other eight must be independent by triangle-freeness. [NineLoss.py](NineLoss.py) checks every such attachment and all nine possible deletions, testing both necessary properties on each remaining induced eight-link. Of the 271 labelled extensions, respectively 136, 58, 72, 2 and 3 allow 1 through 5 deletions. There is no larger case. The [Lean finite check](../Order67G11LowerNine.lean) also proves the upper bound five from the seven codes.

Each light vertex designates all eight neighbours and each vertex of internal degree nine designates any four forcing neighbours. Other vertices designate none. For candidate x let l be the number designating it. Removing x loses at least 1+l vertices if a live child remains. Charge x
\[
16+2(l-p(q(x))), \qquad p(0)=8,\quad p(1)=4,\quad p(2)=\cdots=p(5)=0.
\]
This is nonnegative and sums to 16t since incoming and outgoing designations have the same total. The verifier's extra test uses l up to 8+q. As before, either this test or the original light-component averaging test suffices for each proposed bound. Each is a separate contradiction under the assumption that all choices fail. Their charges are never added together.

At 29 highs Order67Lower.py uses this stronger unweighted recursion for the even excesses 32–38, 40–46 and 48–102. Order67Small29.py combines it with WEIGHTED for the remaining even excesses 8–30. Case E also sets STRICTCUT, using the [stronger cut](Order67StrictCut.md) when at least three vertices leave. Only rows of live size at most 38 and their smaller children are used for this mode.

Run `python3 -B VerifyLowerFrontier.py` in this directory for the complete replay, including the catalogue checks. The [Lean terminal lemmas](../Order67G11LowerTerminal.lean) check the summed degree inequality and weighted arithmetic for every residual order, assuming the local comparison estimates.
