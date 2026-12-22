# Degree populations at excess sixteen

The companion CSV lists candidate populations of a single minimal
witness. A row marked open has passed necessary tests only.

Start with orders 25 to 31 by the order theorem, the transferred
order-24 frontier and the old strict mixed-price bound. Write n for
order and d8 through d12 for degree counts. Degree thirteen is
excluded by [No13.md](No13.md). Generate every population with

    d9 + 2 d10 + 3 d11 + 4 d12 = 16,
    513(d10+d11) + 1400 d12 ≤ 24072−760n.

When n≤28 require at least one vertex of degree at least ten by
[HighDegree.md](HighDegree.md). The second inequality is the slack
budget from No13. The cited results already force the unique degree
population at n=31.

The fixed-population check removes 59 of these 204 candidate rows.

| n | Initial | Excluded | Open |
|---|---:|---:|---:|
| 25 | 61 | 32 | 29 |
| 26 | 54 | 23 | 31 |
| 27 | 43 | 4 | 39 |
| 28 | 26 | 0 | 26 |
| 29 | 13 | 0 | 13 |
| 30 | 6 | 0 | 6 |
| 31 | 1 | 0 | 1 |

## Matching a fixed population

Use the same small and large local tests as No13 including its
forbidden labels, and the same fields m,u,v,p. For each small
marking record the minimum number k of large neighbours that can
pass the forced position and post-recolouring path tests. For speed
the code tests the orders together. The path condition weakens with
increasing n because only the omission limit changes. At each k
try to extend the range of passing orders downwards. A failed
order in a specified placement also fails at every smaller order
in that placement.

Let N=d9 and K=d10+d11+d12. Require the heavy neighbour count h
to be at most N+K minus the heavy indicator of the centre. Apply
the same availability rule for the d8 light vertices. At an eight
or nine require k≤K and replace k by at least h−N plus the nine
indicator, since at most N other nines can serve an eight and at
most N−1 can serve a nine. This replacement can still underestimate
the true count. The resulting u and v are upper bounds on the
actual local fields since k is subtracted in their definitions.

## Integer certificate

For each excluded row, the last ten entries give a positive scale
S and integer prices with

    S s ≥ A_d + C m + D u + F v + U p.

The replay checks every eligible local column, with D,F,U
nonnegative. By the cancellations and nonnegative aggregate fields
proved in No13, the sum of the A_d prices counted with population
multiplicity is a lower bound for scaled total slack. In every
excluded row this exceeds S(24072−760n). No solver status is used.

Run `python3 -B Population16.py` with GCC and assertions enabled.
The replay checks all rows in generation order, including that no
population is missing.
