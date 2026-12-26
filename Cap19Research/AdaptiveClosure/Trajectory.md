# A finite trajectory certificate at 19/147

The decisive information is **which vertices were already deleted** when the maximum score first fell below a given threshold. Recording the current degrees at the moment of deletion makes this information available from a histogram. Every threshold and the terminal comparison then constrain the same choices.

The certificate in [prices147.json](prices147.json) covers all 8,256 pairs of support size and deletion count and all 31 terminal peaks. Its 61 price directions give a smallest integer margin of **27,514** at $(s,k,m)=(33,13,-10)$. At this cell direction 41 gives a target of 53,152,380 against an upper bound of 53,124,866. These figures come from the external integer replay. The Lean interface is `Bid.fits` in [Bid147.lean](lean/Bid147.lean), with a separate finite checker in [Grid147.lean](lean/Grid147.lean).

## Reproduction

Run the following from this directory with NumPy installed.

```sh
python3 -B trajectory.py
python3 -B audit147.py
```

[audit147.py](audit147.py) recomputes the tightest cell with Python integers, including all eligible choices for the last vertex. The Lean checker proves that its last-vertex maximum can use $e=0$ and $B=h$ because these choices preserve eligibility and minimise payment. The checker takes that shortcut only for the last vertex.

The following tests zero selected coefficients, hold every other coefficient fixed and rerun the grid. They show what this particular certificate uses. A different choice of prices could behave differently.

| Coefficients omitted | Uncovered cells | Minimum margin |
|---|---:|---:|
| None | 0 | 27,514 |
| Inactive identity | 9,514 | −20,942,732 |
| Suffix variants `cs` and `ts` | 33,613 | −43,668,113 |

The optional SciPy search uses floating point to find prices. It rounds the result of each solve and accepts it only if the integer replay excludes the pivot. It may find a different cover.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B search_trajectory.py /tmp/trajectory-fresh.json
```

## One walk, three active roles

Fix $C=19$, $n=147$, $q=20$ and $\beta=16$. Assume the active marked relation is noncolourable and the witness order and excess floors are $q,\beta$. Take one paid adaptive walk with $k$ nonterminal choices and one terminal choice. Let $S$ be the initial live set of size $s$, $U_i$ the live set after $i$ nonterminal choices, and $P_i$ the remaining vertices. Set

$$
j=k+1,\quad g=s-q-k,\quad L=16+8k,\quad
\Delta=11\lfloor g/11\rfloor+3\lfloor g/19\rfloor .
$$

Here $q\le s\le n$ and $0\le k\le s-q$. All marked and bare edges refer to the original host. The initial row $(l,z,b,a,w)$ has the meaning in [Integer19.md](Integer19.md). On an active row set $x=w-8$, $h=b-a$ and $I=3x+2b-22$.

At time $i$, a live vertex has current marked excess $e$ into $U_i$ and bare degree $B$ into $P_i$. These satisfy $0\le e\le x$ and $h\le B\le b$. Write $E_i$ for the sum of the current marked excesses over $U_i$. The vertex score is $3e+2B-22$. The maximum score on $U_i$ is nonincreasing since live sets and remaining sets shrink. Let $m$ be the maximum on $U_k$, just before the terminal choice. As $E_k\ge16$, some live vertex has $e\ge1$, giving $m\ge-19$. The degree cap gives $m\le11$.

| Role | Multiplicity | Additional data |
|---|---:|---|
| Active and never erased | $s-k-1$ | Original row only |
| Nonterminal choice | $k$ | Current $e,B$ with $3e+2B-22\ge m$ |
| Terminal choice | $1$ | Current $e,B$ with $3e+2B-22\le m$ |
| Initially inactive | $n-s$ | Original row only |
| Untagged comparison degrees | $2(n-s)$ | Degree $0\le d\le19$ |
| Tagged comparison degrees | $2(s-k-1)$ | Degree $0\le d\le19$ |

Every nonterminal choice maximises score. Either terminal rule suffices because any final choice has score at most $m$. The count and score tests also apply when $k=0$.

## Base columns

Write $W$ and $W_I$ for total and initially inactive width. Write $D_0,D_1$ for the two comparison sides' combined degree sums in the untagged and tagged groups. Let $D$ be the full set of erased vertices. The equalities have signed multipliers.

* `u` and `v` give $\sum(lb-a)=0$ and $\sum(lz-w)=0$.
* `inactive` gives $W_I-D_0=\sum_{D}(2h+z-w)$. No inactive vertex is erased. Each erased vertex removes exactly these incidences to the inactive set. Transpose the two edge counts and use the side-load identity on the inactive set.

All other multipliers are nonnegative.

* `paid` uses $W-D_0-D_1\ge\sum_D(16+2e+4B)$. Each deletion pays the displayed amount. The terminal width identity permits dropping additional nonnegative credit.
* `Z` uses $\sum -Z(19,146-k,d)\ge0$ over the two terminal degree groups, with the edge floors in `cert.py` and `comparison.py`.
* `F`, `G`, `H` use $\sum F\ge3L$, $\sum G\ge0$, $\sum H\ge0$ with the host coefficients of `cert.terms`. The triangle input is the rank bound on this walk.
* `root` and `energy` give $\sum_S x\ge L$ and $\sum_S x-2\sum_{i<k} e_i\ge L-\Delta$, where $e_i$ denotes the actual chosen excess at step $i$.
* `reserve` counts the never-erased active rows with $2h\le m+22$. At least $q-1$ vertices of $U_k$ are never erased and each has score at least $2h-22$, proving the bound.

The energy calculation works on every suffix. An ordinary step costs at least $8+2e_i$. A large split can save at most $11$, and a whole loss can save at most a further $3$. These consume respectively at least $11$ and $19$ extra live vertices, with whole losses counted among the large losses. At stage $i$, at most $s-i$ vertices remain live and at least $q$ are needed after the remaining $k-i$ choices. Thus $g$ bounds the extra losses on the suffix. In particular,

$$
 E_i\ge16+8(k-i),\qquad
 E_i\ge16+8(k-i)+2\sum_{i\le t<k} e_t-\Delta .
$$

## The threshold columns

Use each odd $r\in[-17,11]$ with $r>m$. A nonterminal choice is early for $r$ if its recorded score is at least $r$, and late otherwise. These early choices form an initial segment, say of length $i$. The maximum on $U_i$ is strictly below $r$, including when $i=k$ by the definition of $m$.

For each active row, write $[y]_0^x=\max(0,\min(x,y))$. Set

$$
 u_r=\left[\left\lfloor\frac{r-1+2(11-h)}3\right\rfloor\right]_0^x,\quad
 d_r=\left[\left\lfloor\frac{I-r+3}3\right\rfloor\right]_0^x.
$$

| Column | Early choice | Other active rows | Lower bound on sum |
|---|---:|---:|---:|
| `c` | 8 | $u_r$ | $L$ |
| `t` | $8+a$ | $x-d_r$ | $L$ |
| `cs` | 8 | $u_r-2e\,\mathbf{1}_{\rm late}$ | $L-\Delta$ |
| `ts` | $8+a$ | $x-d_r-2e\,\mathbf{1}_{\rm late}$ | $L-\Delta$ |

The capacity bound follows since every vertex in $U_i$ is outside the early choices and has excess at most $u_r$. For the touch bound, each surviving high vertex has lost enough contacts to pay $d_r$. A vertex no longer live can pay from its initial excess. The excess-drop identity covers these lost excesses and marked contacts. Bare losses on the surviving vertices cost at most $\sum_{\rm early}a$, and the unused excess $x-d_r$ of each early choice can be returned. This is the signed clipped form of the weighted touch argument in [Variable.md](Variable.md). Rearranging gives

$$
 E_i\le\sum_{\rm not\ early}u_r,\qquad
 E_i\le\sum_{\rm not\ early}(x-d_r)+\sum_{\rm early}a.
$$

Combine each bound with both suffix floors. Pricing only odd thresholds is a sufficient finite choice. The check does not require a guess for any first-failure time.

## Integer separation

For a fixed $(s,k,m)$ multiply each column by its price and sum. Prices whose threshold is at most $m$ are dropped from both sides. Take the maximum row value separately in each of the six roles, and multiply each maximum by the prescribed multiplicity. Their sum is an upper bound. A strict excess of the priced lower bounds over this sum excludes the entire cell. The checker takes the largest of the 61 resulting margins in each cell and requires the smallest of those margins to be positive.

All inputs to the check are integer coefficients or enumerated finite data. The checker rejects unknown keys, inadmissible signs, noninteger prices and magnitudes above $10^7$. It checks the unpriced coefficient bounds, then uses a worst-case absolute sum to verify headroom for signed 64-bit arithmetic. Discovery is unnecessary for replay.

The conclusion is confined to the stated K₄-free literal-cap obstruction. The arithmetic does not assume a value of the Ramsey function or give an all-orders result.
