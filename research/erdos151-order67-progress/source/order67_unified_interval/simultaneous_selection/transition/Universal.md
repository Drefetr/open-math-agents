# Original degree costs for every signed boundary

Use the hypotheses, notation and degree function u of ZeroBoundary.md.
The zero-boundary assumption can be dropped for **both inequalities
involving only original degrees**. In particular every 33-high original
candidate in this branch satisfies

\[
 X_0+M+F\ge \sum_{H_0}(u-9)_+\ge Y_a\ge65.
\]

Let m count retained marked crossings in the minimum signing. For each
exterior vertex write h for its retained marked degree and put
\[
 B=\#\{x\in O:h_x=5\}+21\sum_{x\in O}(h_x-6)_+.
\]
Then
\[
 22X_0-48N_{67}\ \ge\ 44(N_{11}+N_{13})-48N_{67}
 \ \ge\ \sum_O(\psi(u)-574-48[b_0\ge6])
 \ \ge\ c_a+\max(0,24m-44)+B.
\]
These bounds do not identify the original and signed high counts.
The separate ZeroBoundary.md bound for actual signed excess on H₀
still assumes m=0.

## Incidence accounting

Use the signing with the least number of positive edits. Every pure
exterior vertex with b>u has one retained link chord, and hence can
charge its 48 excess score to a negative incidence at a mixed neighbour.
The charges are distinct incidences. Write t for the number charged to
active vertices. Then t≤min(D−e−m,D₀−e₀−m) by active degree slack and
the number of deleted crossing edges. At m=0 also use the bounds of
ZeroBoundary.md, since the positive neighbour is then active as well.

For mixed exterior vertices let n be the number of incident negative
edits. With g as in the degree-five peeling of Selection.md,
\[
 29w-P(w)-\psi(u)+48n+[h=5]+21(h-6)_+
 \ \le\ -5(h-g-5[g=5]).
\]
Before the last two terms on the left the maxima at h=5 through 13
are 24, 0, −26, −52, −81, −110, −139, −168, −197. The checker tests
all original degrees, splits and possible values of g. Thus the mixed
score pays even for unused negative incidences. On summation over O
each peeled internal edge cancels. The active vertices never peel
because the critical union survives. Each peeled crossing therefore
adds five to the right side and the total is at most 5m.

The active score is 522a−29(2D−e−m). Summing and using the simultaneous
loss L gives the lower bound
\[
 29\cdot1336-L+29(2D-e)-34m-48t
 -522a-622\cdot33-574(34-a)+B
\]
for the displayed sum over O. Minimize over the ranges of
ZeroBoundary.md with m≤min(D−e,D₀−e₀), using m=0 or m≥5 by Cut.md.
For a fixed original triple and m, Universal.csv gives the resulting
minimum before adding B in the score column. The required column
is the implied lower bound on the original sum of (u−9)₊ over H₀.
It follows from the two affine majorants of ψ as in ZeroBoundary.md.
All score minima are at least cₐ+max(0,24m−44).

Run `python3 -B Universal.py` for the local bounds and the full
arithmetic check. Use `--write` to regenerate Universal.csv.
