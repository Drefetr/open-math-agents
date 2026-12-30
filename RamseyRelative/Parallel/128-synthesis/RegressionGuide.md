# Counterexamples and regression controls

Use alongside the [structural guide](StructuralGuide.md). Each example tests a specific inference. None realizes a minimum-marked first failure. Sections refer to the linked paper. The scripts check finite instances of the arguments.

## Eight-vertex counterexample to sparsest-top selection

On vertices 0 through 7 take edges `01 05 06 13 16 17 24 34 35 56 67`. The triangles are 016, 056 and 167. The bare edges are 13, 24, 34 and 35. The cap is five. Write $p_T(b)$ for the largest $\alpha(J_B)$ over the $b$-subsets $B$ of a fixed maximum safe set $T$, using the [exact return-block test](TopBlocks.md). Endpoints $b=0,5$ are included because an allocation may use either in a component.

| Top | Induced edges | $p_T(0)$ | $p_T(1)$ | $p_T(2)$ | $p_T(3)$ | $p_T(4)$ | $p_T(5)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 02367 | 2 | 0 | 0 | 1 | 1 | 2 | 3 |
| 01457 | 3 | 0 | 1 | 1 | 2 | 2 | 3 |
| 01257 | 3 | 0 | 1 | 1 | 2 | 2 | 3 |

For example, in the sparse top the outsiders $1,4,5$ force respectively $\{0,3,6,7\},\{2,3\},\{0,3,6\}$. No two fit into three retained points. In top 01457 keep 145 to retain outsiders 2 and 3. In top 01257 keep 125 to retain 3 and 4. Neither outsider pair has a triangle with a returned pivot.

**Optimal allocation over copies.** In $h$ disjoint copies a maximum takes a top in each copy. Conflicts are local, so for total retention $b$ the optimum is the maximum sum of the profile entries over allocations summing to $b$. There is no assumption of equal allocation.

* The unique sparsest choice in every copy yields $\lfloor 3b/5\rfloor$. Each entry is at most three fifths of its cost. Fill copies to five, then use the remainder in one copy to attain the bound.
* Choosing either denser top in every copy yields $\min(b,\lfloor(b+h)/2\rfloor)$. Each copy returns at most its retained count and at most half that count plus one half. Give one retained point to as many copies as possible. After all copies have one, each further pair buys one more outsider up to five points per copy. An odd leftover costs one point without increasing the value. The sparse profile is dominated entrywise, so mixing in sparse tops cannot improve this optimum.

At $b=3h$ the values are $\lfloor9h/5\rfloor$ and $2h$. The loss is exactly **$\lceil h/5\rceil$ outsiders**. The order $8h$ is below $M(5h)+1$ since disjoint edges give $M(5h)\ge10h$. This disproves sparsity as an unconditional optimization rule for this construction. It does not rule out a theorem using extra first-failure hypotheses.

The [standalone check](top_regression.py) enumerates all 256 vertex subsets, compares direct conflict coverage with the independent sets of $J_B$ on all 96 retained subsets of the three tops, and checks the allocation formulas by dynamic programming through 100 copies. The argument above covers arbitrary multiplicity.

## Deletion and changes of contact

| Construction | What fails | What still works or remains untested |
|---|---|---|
| [Private paths on a minimal edge-Ramsey graph, section 5](SimultaneousOwnership.md) | All local ownership obstructions can coexist and even simultaneous erasure can fail at the original cap. | A separator reduction excludes the family at first failure. |
| [Protected bare contacts, section 4](FullySharp.md) | Any fixed budget on the number of lost old bare edges can be defeated, even allowing new triangles in an equal-order repair. | A separator pays. This does not exclude replacing a whole neighbourhood. |
| [Arbitrarily long implications, section 7](ForcedShores.md) | The required-edge forcing system can be insoluble for arbitrarily long paths. | For even length in copies, paired sites repair the same opening using actual losses. Other lengths permit a different opening. |
| [Scaled pentagon, section 4](DeficitColouring.md) | Testing only a fixed number of shallow deficits misses a failure of ideal splitting. | The obstruction concerns that assignment problem. It gives no global deletion lower bound. |
| [Single overlap component, section 5](ForbiddenPackings.md) | A large gain from two forbidden-set packings can coexist with an unbounded splitting gap. | Check direct deletion first in the range of the dominance theorem in section 4. That theorem concerns this construction only. |
| [Boundary incompatibility](BoundaryGain.md) | Deletions confined to the opening and its region can all fail while boundary losses recover the sites. | A deletion reaching across the boundary pays. The [same family, section 7](CoupledTraces.md), separates unit-demand packing from actual deletion cost by an unbounded factor. |
| [Independent pools, sections 4–6](PooledReturns.md) | Pairwise resistance and failure of all permanent groupings can coexist with pooled descent. A second family resists the entire designated pool. | Both have affordable deletions elsewhere. A designated pool does not establish resistance throughout a first failure. |

## Certificates and signing

| Construction | What fails | What still works or remains untested |
|---|---|---|
| [Pinned octahedron, section 6](InductiveReturns.md) and [tip release, section 5](TipRelease.md) | Triangle-free mandatory pairs do not guarantee a certificate. Releasing retained points can still miss every tested jump. | A separate region pays. Failure to certify every safe selection leaves individual returns open. |
| [Shared-root triangles, section 4](LayerPrices.md) | Erasing all marked crossings can require arbitrarily many omissions. | Flexible crossing signs isolate the root with no omissions. |
| [Odd wheels and a ring of edge-Ramsey graphs, section 4](KernelDescent.md) | An odd pairing cycle can overstate the obstruction on a fixed support. Conversely even high connectivity with noncut vectors need not give a local signing. | The wheel loses its spokes safely. The blown-up ring has insufficient order at large multiplicity. |
| [45-vertex circulant, section 1](RankThree.md) | Full real incidence rank excludes every bipartite binary support, including under arbitrary positive independent-class blow-ups. | Modulo-five colours split all triangles. The control separates signing from bipartite pairing and leaves the binary trace question open. |

## Replaying the controls

Run Python with assertions enabled from this directory. The [circulant check](rank_three.py) computes rank over the field of five elements. The [kernel check](kernel_descent.py) compares restoration and trace tests, including a separate noncut example. The [layer check](layer_prices.py) compares prescribed erasures with direct subgraph enumeration. The [return](inductive_returns.py) and [release](tip_release.py) checks cover pinned certificates. For the contact examples see the [implication](forced_shores.py), [deficit](deficit_colouring.py), [boundary](boundary_gain.py), [deletion](coupled_traces.py) and [pool](pooled_returns.py) scripts. The unbounded statements depend on the paper proofs.
