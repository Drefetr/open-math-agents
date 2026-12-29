# 64 · Strict surplus and safe traces in the thick core

**Paper result.** A nonempty tight family of marked edges must contain at least two double edges. If it contains every edge of every triangle it touches, it must contain **at least eight**. In particular the incidence inequality is strict throughout the all-multiplicity-at-least-three regime. In that regime the first-failure order also forces average total degree at least $9+9/55$ in each marked component.

The full Ramsey-relative comparison is open. The results below also give a strict deletion bound for a turn on an odd cycle, a degree bound at a tight odd-cycle link, and a limit of the erasure approach.

## Hypotheses and inputs

For a finite simple $K_4$-free graph a bare edge is in no triangle, a double edge in exactly two. An edge in any triangle is marked. A safe set contains no bare edge or triangle. Write $S(G)$ for its maximum size and $M(C)=R(3,C+1)-1$. At the least failing cap take $n=M(C)+1$ and minimize the number of marked edges over **all** hosts at that order with $S(G)\le C$. Assume this minimizer has no weak edge, i.e. each marked multiplicity is at least two. No further tie-break is needed.

Intrinsic safety on an induced graph implies safety in its host. Hence restriction to $n$ is legitimate. We recompute markings after every change and use smaller-cap comparison only to bound orders. A good signing would split every triangle between two signs, giving a triangle-free comparison by keeping bare edges and one sign. The minimizer therefore has marks. Even a nonempty partial signing splitting every triangle touched is impossible. Erasing its negative edges preserves all forbidden sets, since positive edges become bare and meet every lost triangle. This would lower the marked count.

We use $C\ge8$ from [48, Bridge §2](../48-synthesis/Bridge.md), the four-point consecutive gain starting at rank three, and
$$
 M(C)-M(C-j)\ \ge\ 4,\ 8,\ 13,\ 18\qquad(j=1,2,3,4\text{ respectively}).
$$
See [60, Bridge §§1–2](../60-synthesis/Bridge.md) and [60, Checks](../60-synthesis/Checks.md). The 13-point increment is the paper result of 54. No five-point consecutive gain is assumed. Additional inputs are [37, Incidence](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md), [38, Rigidity](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Rigidity.md) and the [moving deletions of 53](https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/README.md).

## Proofs and use in synthesis

1. **[Surplus](Surplus.md).** Let $\Gamma(U)$ be all triangles containing an edge of $U$. A tight block has $|\Gamma(U)|=|U|$. Positive-weight rank forces all perfect matchings of its incidence graph to have the same permutation sign. A central alternating cycle then has length at least ten. We apply the Pfaffian brace theorem of Robertson, Seymour and Thomas after merging degree-two vertices. For a block with complete triangle rows, contracting the double-edge trees charges the required lengths of lifted squares to their tree distances. The resulting eight-double lower bound applies to whole triangle components connected by shared edges. It is not claimed optimal.
2. **[Pair](Pair.md).** For consecutive $abc,abd$ on a double $ab$, delete their four labels and a common exterior set $X$ permitting both returns $acd,bcd$. Cost at most nine is impossible. At ten the actual remainder has order $M(C-3)$ and intrinsic maxima survive **four** additional deletions. Restoring any one deleted exterior label forces a conflict with a tip alone. For consecutive rows $abd,abc,acx,cxz$ around a double-edge cycle with next joining edge $xz$ and $xd$ absent, this forces $xz$ into every over-cap set on the restoration. Alternating the cycle after the row $cxz$ disappears makes $xz$ bare, a contradiction. Thus the cost is at least **eleven** in that configuration. The proof also treats a path toward the cycle and couples both private witnesses to the same surviving maxima.
3. **[Wheel](Wheel.md).** On every odd unicyclic component, including arbitrary attached trees, private witnesses admit explicit avoidance constraints. No two consecutive triangles can have the same remainder after deleting their triangle vertices. A shared high-multiplicity edge also has a witness avoiding all its tips in the unicyclic components. For a full marked link of length $2t+1$ with $b$ bare neighbours at its centre and $M(C)-M(C-1)=b+t+1$, adjacent rim labels have marked degree sum at least **16**. Hence the rim sum is at least $8(2t+1)$, in particular **40** for a pentagon with one bare neighbour. Exterior pentagons force further private triangles away from the wheel.
4. **[Degrees](Degrees.md).** When every marked multiplicity is at least three, return a centre with up to three independent neighbours. At equality the minimum exterior covers must be disjoint for every choice. A common tip chosen twice would beat the order bound. This forces at least three marked neighbours of total degree at least ten at each marked vertex of degree at most nine. Weighted counting gives the stated component average. This proof uses the original cap and order. It cannot be applied simply by peeling.
5. **[Controls](Controls.md).** A variant of [37's obstruction](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md) realizes arbitrary odd unicyclic shapes with private witnesses arbitrarily far apart. A second construction realizes equality in the pentagon degree test, intrinsic survival under three further deletions, and resistance to **all edge erasures** on every tested restoration. Both have full-order comparisons. These examples do not assert first-failure minimality.

## First open implications

The odd unicyclic block itself is tight by counting, so strictness there would require excluding it. No argument here forces a common exterior of cost at most ten, a turn with the specified missing contact, or a tight wheel link in every failure. In particular local separation of private witnesses does not provide a descent.

For synthesis, first separate whole triangle components from double-edge components. Charge a unit of surplus to each whole component with at most seven doubles. For each adjacent pair of rows on a remaining odd cycle form the four-label exterior cover in [Pair §1](Pair.md) in both directions. At cost ten retain the **same** $P$ and the complete sets of possible tip conflicts for each restored point. The next question is whether several forced pairs in one restoration can be made bare together when no single pair is compulsory. The single-pair proof already covers a continuation through a missing cycle row. In the pentagonal equality case [Controls §2](Controls.md) shows why more exterior erasures on those domains alone will not suffice. In the all-high-multiplicity case the remaining problem is a comparison for components satisfying both strict incidence and the order expansion tests.

## Evidence and provenance

The new general proofs and both constructions are on paper. No new Lean result is claimed. The only finite control is [check.mjs](check.mjs), with all inputs included. From the repository root run

~~~sh
node RamseyRelative/Parallel/64-thick/check.mjs
~~~

The JavaScript was executed in V8. It verified four residue certificate families and all 211 rim/deletion choices with zero successful spoke payments. An independent enumeration by unions of negative shores agreed, and [Controls](Controls.md) gives the independent paper exhaustion. These controls do not search for first failures.

The refreshed source was `research/rr-60-synthesis` at `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the reference. The executor failed to start, so the GitHub connector supplied an isolated branch `research/rr-64-thick` at that exact commit. The branch was absent on inspection. Earlier readings used the pinned commits above. Only `RamseyRelative/Parallel/64-thick/` is changed. No overlays, certificates, verified imports or numerical endpoints were changed.
