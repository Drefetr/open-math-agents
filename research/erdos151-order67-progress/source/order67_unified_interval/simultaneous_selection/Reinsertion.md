# Reinsertion after any sequence of active deletions

This extends the reinsertion comparison of SmallSelection.md to the whole
weighted deletion table. Under the same hypotheses and computer-assisted
inputs, a noncolourable order-67 candidate with 33 highs must satisfy
\(X\ge37\) in the **original** graph. Use the contact cap in
upper/Upper33.md to know that the induced marked excess \(e\) is at most
46. Here \(e\) counts all marked edges on the active population, so it may
exceed the critical-union excess \(E\).

| e | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| X at least | 37 | 41 | 43 | 48 | 52 | 57 | 60 | 64 | 68 |

| e | 32 | 34 | 36 | 38 | 40 | 42 | 44 | 46 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| X at least | 72 | 76 | 76 | 55 | 58 | 63 | 64 | 67 |

Intersect these bounds with the independent exclusions and the more
specific rows in SmallProfiles.csv. The tables below use the original
high count and do not make a signing reduction.

## A potential that survives the recurrence

Fix the set \(S\) of vertices of completed bare degree at least nine.
Every such vertex has marked degree at most four and stays outside every
active set. Use the spoke costs, initial completed marked link parameter
\(k\), and fee \(F_v(y)\) in SmallSelection.md, now with
\(\theta=(0,\ldots,0,6,16,30,44)\). The four-position star rule still
applies if a vertex has four marked neighbours at a later step, since it
has then lost none. On a current restriction use current degrees in the
fee, and let \(j\) be the number of marked neighbours in \(S\). No member
of \(S\) is deleted, so \(j\) is fixed. Define
\[
Q=29W-\tfrac12\sum_{v\in S}\mathbb E F_v(y),\qquad
y\text{ uniform on }h_v-j,\ldots,h_v.
\]

On deleting an active vertex with internal marked degree \(8+p\) in the
current induced marked graph, bare degree \(5-z\) and another \(g\)
marked neighbours outside the current active support, \(29W\) drops by
\(29(36-4z+2p)+58g\). A bare neighbour in \(S\) loses at most 14 of
half its fee. A marked neighbour there loses at most 58 of half its fee.
Indeed pair the old and new ranks by shifting both \(y\) and the lower
end of its interval down by one. The checker verifies this inequality for
every possible local input. Thus
\[
Q_{\rm before}-Q_{\rm after}\ge29(36-4z+2p)-14(5-z).
\]
The \(g\) allowance absorbs all marked-neighbour charges. Disappearing
active vertices that were not physically deleted retain their incident
edges for this calculation. The live sets and their induced marked
excesses are recomputed separately, as required by Upper32.

At any terminal restriction, start with complementary colours outside
\(S\) and insert \(S\) in a common uniform order, choosing the spokes of
the two comparisons separately. In the sum over both comparisons, each
missing edge copy costs 116 in the degree score \(58i-\theta(i)\).
The inserting endpoint pays at least its penalty at its bare degree
plus the selected spokes. Decreasing a spoke count increases the missing
copy charge by 116 while decreasing the penalty by at most 14.
Consequently \(Q\) bounds the expected average degree score from above.
The old terminal lower bound for that average applies by the
closed-neighbourhood argument of StrongerDeletion.md.

These are exactly the deletion and terminal estimates used in
[Upper32.md](../../order67_lower33/Upper32.md). With the same loss entry
\(L(a,e,D)\), induction gives \(Q+L\ge29\cdot1336\).
The checker imposes this as **reinsertion** after multiplying by 120.
It independently retains the previous weighted score as **old**.
Only the original population and the loss bound are shared. The
deletions, terminal comparisons and colour choices need not agree.

## Original degrees and integer replay

As in SmallSelection.md, count completion endpoints with multiplicity.
In the original graph run the same argument with \(S\) fixed by the
completion. Its vertices have at most four original marked neighbours.
The original contact model is needed only after completion. The **old**
and **reinsertion** rows gain at least 132 and \(40\cdot132\),
respectively, per added endpoint. Both price vectors cover the entire
possible increase in \(1000X\). Hence the lower bounds transfer to the
original graph.

Run the following with Python 3.10 or later, assertions enabled and g++
supporting C++17. The small checker verifies the local spoke bounds.
The earlier upper checker verifies the critical loss inputs.

~~~sh
python3 -B order67_unified_interval/simultaneous_selection/SmallSelection.py
python3 -B order67_unified_interval/simultaneous_selection/upper/Upper33.py
python3 -B order67_unified_interval/simultaneous_selection/Reinsertion.py
~~~

The last command checks 82,342 columns with each of two integer prices.
It evaluates the signed residual of each actual cut separately, charges
positive errors of other families at the prior mass limits and verifies
the complete CSV. The early and later prices are in ReinsertionEarly.json
and ReinsertionPrice.json respectively. The audit covers even excesses
through 102 for reuse. In ReinsertionProfiles.csv the status X means the
bound exceeds the trivial maximum \(4H=132\). The status passes_X says
only that this one test passes. It includes rows excluded separately.
