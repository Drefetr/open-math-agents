# Counterexamples and regression controls

Use alongside the [structural guide](StructuralGuide.md). Each example tests a specific inference. None realizes a minimum-marked first failure. Sections refer to the linked paper. The scripts check finite instances of the arguments.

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
