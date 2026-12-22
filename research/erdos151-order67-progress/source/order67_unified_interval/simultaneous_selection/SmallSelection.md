# Simultaneous selections after one active deletion at 33 highs

Assume the standing hypotheses and computer-assisted inputs of
[Order67Lower33](../../order67_lower33/Order67Lower33.md), including the earlier
order, strict density, contact, critical-link and comparison-floor inputs.
Take an order-67 counterexample with 33 highs in the noncolourable branch.
Write \(A\) for the union of the supports of all minimal marked obstructions,
\(a=|A|\), and \(J\) for the full induced marked graph on \(A\). Set
\[
e=2|E(J)|-8a,\quad D=\sum_A(5-b),\quad q=D-e,\quad
P=|\{v\in A:b_v=5\}|,\quad X=\sum_v(b_v-9)_+ .
\]
In particular \(e\) includes the induced marked edges omitted from the critical
union. The distinction matters in applying these results to a critical-union
table. The following bounds hold **before** completing among existing highs
and also after that completion.

| Induced excess e | Maximum q | Minimum X | Maximum q if P=0 | Minimum X if P=0 | Surviving rows |
|---:|---:|---:|---:|---:|---:|
| 14 | 14 | 36 | 14 | 60 | 74 |
| 16 | 13 | 38 | 12 | 62 | 120 |
| 18 | 12 | 39 | 10 | 65 | 138 |
| 20 | 10 | 44 | 7 | 68 | 108 |

These are necessary bounds. For \(P>0\) and \(q\ge8\), one always has
\(X\ge48\) in these four excesses. The calculation leaves 440 aggregate
rows open. A row fixes \((a,e,D,[P=0])\), without asserting any realization.
All 8,106 rows and their conditional bounds are in SmallProfiles.csv.

## Which deletion is available

At \(e\le20\) every minimal obstruction spans \(A\). Otherwise the strict
density and cut arguments of Order67Lower30 give \(e\ge14+8\).
Consequently **every** active deletion admits a good colouring of the
inherited marked edges. Write \(a_v\) for marked neighbours in \(A\) and
\(g_v=h_v-a_v\) on \(A\). All active vertices have \(a_v\ge8\).
The number of marked crossings is at most
\(q=\sum_{v\in A}(g_v+13-d_v)\).

Use the common population and contact columns of Order67Lower30, with
\(H=33\), 34 lows, \(24\le a\le34\) and \(2e>a\). Include the all-high
root inequality with this value of \(H\) and the small-excess rows of
[Boundary.md](../../order67_lower33/Boundary.md). Specifically the old
weighted score, crossing and incidence rows apply on every branch.
Use the **weak** and **donor** rows when \(P>0\), taking
\(N=34-\lceil(14+q_{\min})/5\rceil\) as an upper bound on \(P\).
Use **bonus** and \(D\ge a\) when \(P=0\).
The fallback constant still works since \(-444-33\cdot116+5000\ge684\).

On the branch \(P>0, q\le7\), impose also inequality (1) of
Order67Lower33 in the plain variant, with the saving weakened to zero.
There are at most ten inactive lows, so the initial four-colouring incurs
zero surplus even at \(a=24\). The three exterior selections and crossing
argument through seven apply unchanged. This uses just the plain
\(\sum_{b_x=5,x\in A}(5-t_x)\) deduction.
Each comparison may select its own colours and deletion.
Their necessary inequalities constrain one common original population.

## A separate pair on every branch

For a second construction choose an active vertex \(x\). Delete it and
take a good colouring. Keep every surviving bare edge in both comparisons.
In the marked graph erase all vertices of \(S=\{v:b_v\ge9\}\), keeping
complementary colours on the remaining graph. Restore \(S\) in uniform
random order. In each comparison independently give each new spoke bit
zero or one so every triangle has one or two selected edges.

If there are \(s\) earlier marked neighbours, at most
\(c(s)=(0,0,1,1,2)_s\) spokes per comparison suffice. The link is
triangle-free on at most four positions. At four positions reduce two to
one when the completed marked link independence number is three, since the
link is then contained in a star. If \(s=2\) and no earlier neighbour lies
in \(S\), one comparison can use zero and the other at most one. Indeed
a present chord has complementary bits. The checker verifies these facts
for all absent, selected and unselected chord patterns.

Let \(f(i)=2(i^2+T_{12}(65-i))-66i\). In either comparison
\(\sum f(i)\le0\) over the comparison degrees \(i\). The verified
inequality \(f(i)+58i\ge564+\theta(i)\) uses zero through nine and
\(6,16,30,50\) at ten through thirteen. For \(v\in S\) put
\(j=|N_M(v)\cap S|\), using the original marked neighbours.
The order makes the number \(y\) of earlier neighbours **before charging
the deletion** uniform on \(h-j,\ldots,h\), counting neighbours outside
\(S\) as earlier. The LP splits each such vertex over \(0\le j\le h-a_v\)
and matches the total in each group by the two orientations of marked
edges in \(S\).

At \(y\) let \((u,z)=(c(y),c(y))\), with the star reduction and with
\(u=0\) if \(y=2=h-j\). Put
\[
F_v(y)=116(y-u-z)+\theta(b+u)+\theta(b+z).
\]
A single missing copy of a marked edge in the pair reduces its summed
degree by two and hence its score by 116. The displayed penalty counts
only the new spokes at their inserting endpoint. Fewer selected spokes
only strengthen the fee since each penalty increment is at most 20.
The possible reduction at a bare neighbour of \(x\) is at most 40 for
the pair. At a marked neighbour in \(S\) the deletion lowers both \(y\)
and its minimum by one. The finite check shows the fee drops by at most
116. Such neighbours are among the \(g_x\) marked crossings.
Thus with \(W=\sum(d+b)\) and expectation over one ordering,
\[
58W-\sum_{v\in S}\mathbb E F_v(y)-C\ \ge\ 2\cdot66\cdot564,
\qquad C\le116w_x-40b_x-116g_x.
\]
Here the following choices of \(C\) suffice.

* When \(P>0\) choose \(b_x=5\), so \(a_x=h_x=8\). Take \(C=116\cdot18-200\).
* When \(P=0\) and \(2(D-a)<e\), the average of \(2b_v+a_v\) over
  \(A\) exceeds 16. Some \(x\) has \(b_x=4, a_x=h_x=9\).
  Take \(C=116\cdot17-160\).
* Otherwise any \(x\in A\) suffices with \(C=116\cdot8\)
  since \(w_x-g_x=2b_x+a_x\).

This is the **reinsertion** row after multiplication by 60. It allows
arbitrary marked boundary size. No independence between the different
ranks or different comparison constructions is needed.

## Returning to the original bare degrees

First fit and verify prices on the completed graph. Let \(Z\) count the
endpoints of the added bare edges with multiplicity. Completion preserves
all marked degrees, marked links, activity, active degrees, and the high
set. Thus \(X_{\rm original}\ge X_{\rm completed}-Z\).

Three rows have certified surplus on the completed population.

* The prior weighted score increases by at least \(174-3\cdot14=132\)
  per endpoint. The deletion loss depends only on \(a,e,D\). The
  comparison proof on the original graph uses the same marked links
  and active vertices.
* For **reinsertion** on the original graph choose the same \(S\)
  defined by completed bare degrees. All its vertices still have at most
  four marked neighbours. The set can be used even if some original
  bare degrees there were smaller than nine. The bound also discards
  penalties outside \(S\). The same proof applies, so the completed
  row gains at least \(60(116-40)=4560\) per endpoint.
* When present, **weak** gains at least \(2\cdot38=76\) per endpoint
  by the paired floor differences in Boundary.md. Its proof needs only
  one active five, a good colouring after deleting it, and the degree
  floors, all valid in the original graph.

The other rows are used solely in the completed graph. In each of the
three prices for the objective \(-1000X\), the weighted sum of the above
surpluses is at least \(1000Z\), checked after scaling. Consequently the
upper bound on the priced objective applies also to
\(-1000X_{\rm original}\). The two prices for \(1000q\) need no transfer.

## Exact replay

Run from the repository root with Python 3.10 or later, assertions
enabled, and g++ supporting C++17.

~~~sh
python3 -B order67_unified_interval/simultaneous_selection/SmallSelection.py
~~~

The checker regenerates the old link and deletion columns, checks the
new local extension facts, and verifies all five price vectors by exact
integer arithmetic. It uses the prior family multiplicity bounds for
positive coefficient errors and checks signs with the prior verifier.
On fixing \((a,e,D)\), exactly one cut column has multiplicity one.
Use its **signed** residual in place of the maximum positive cut error.
The rounded bounds in the CSV are therefore separate for each row.
The three X prices x0, x1 and x2 correspond to \(P>0,q\le7\),
\(P>0,q\ge8\), and \(P=0\), respectively. Price q0 corresponds to
\(P>0\) and q1 to \(P=0\). A row marked debt has \(D-e\) above its
conditional cap. The checker compares the entire regenerated table to
the CSV. Run the prior Check33.py separately for the inherited finite
selection and crossing tests. These arguments rely on the same earlier
computer-assisted inputs and have no end-to-end Lean proof.
