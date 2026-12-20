# Comparison floors for the original lower bound

At research tip 2746c6e9dcff5eba1873382b86a20ce4f1bf4e73, four commits after Lower33 (6be97b7fe59748a78929ef85a2ca8cd6c7f404a1), **dropping the two catalogue arguments breaks the retained route**. Keep the floor inputs explicit. This is a decision about the existing inequalities. A different derivation of the floors or different prices could bypass these enumerations. There is no implication that the conjecture requires a census.

In order67_lower33/Check33.py, finite() requires at every degree k from 0 to 13

    2(k² + T₁₂(65−k)) − 8k − θ(k) ≥ 564

with θ zero through 9 and then 6, 16, 30, 44. This follows from the selected order-66 comparison proof in §4 of Order67Lower33.md. Equality at k = 7 through 12 forces at least 261, 250, 237, 225, 213, 201 at orders 58 down to 53 for this particular pointwise certificate. At k = 13 the six extra units are used in the slack cases. These are retained after the shortcut and in the fallback.

The following exact test keeps the elementary improvements (11,47), (12,51), (12,58) and varies the additions to (100,109,117) at cap ten and orders 37–39. Each line propagates the whole previous row afresh using order67_lower/Order67LowerFloors.py. The last column is the minimum of the displayed left hand side.

| Additions | T₁₂ at orders 53 to 58 | Minimum |
|---|---|---:|
| 000 | 200 212 223 235 247 261 | 558 |
| 001 | 200 212 223 235 248 261 | 560 |
| 002 | 200 212 223 236 249 261 | 560 |
| 010 | 200 212 223 235 247 261 | 558 |
| 011 | 200 212 224 236 249 261 | 562 |
| 012 | 200 212 224 237 250 261 | 562 |
| 100 | 201 212 223 235 247 261 | 558 |
| 101 | 201 212 223 235 248 261 | 560 |
| 102 | 201 212 223 236 249 261 | 560 |
| 110 | 201 213 225 236 247 261 | 558 |
| 111 | 201 213 225 236 249 261 | 562 |
| 112 | 201 213 225 237 250 261 | 564 |

In 000 the failure at k = 8 costs six units. No subset of the three improvements gives the unchanged certificate under this propagation. This obstruction is independent of the outcomes of individual dual prices. In the earlier weighted deletion replay the first failed retained price with 000 is 28_e8.json. The signed numerator −6,620,533,263 plus the 78,729,063,030 allowance yields +72,108,529,767.

[Goedgebeur and Radziszowski](https://arxiv.org/pdf/1210.5826) use index s+1 for independence cap s. Theorem 2 gives the elementary envelope. Table 5 supplies the cap-nine lower bounds from order 29 and the exclusion of order 42. Table 15 gives the separate class counts for orders 31 and 32. Validity and inequivalence alone give only lower bounds on those counts. Treat coverage, the finite overlap proof and the numerical input floors as mathematical obligations until checked. A replay of a table does not prove that every host yields an accepted row.
