import RootedColoring
import RootedCertifiedLinkSeven

namespace Erdos151.RootedColoring

/-- The seven-neighbor hypothesis is discharged by the checked link certificate
from the merged threshold-13 reduction. `Erdos 151 Research Results.md`
records its source revision and how to build `RootedCertifiedLinkSeven`. -/
theorem exists_rooted_edge_coloring_certified {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) (hG : G.CliqueFree 4)
    (hdegree : ∀ x, G.degree x ≤ 8) (hedges : G.edgeFinset.card ≤ 28) :
    ∃ color : V → V → Bool, GoodEdgeColoring G color ∧
      ∀ x, G.Adj root x → color root x = true :=
  exists_rooted_edge_coloring G root hG hdegree hedges
    Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7

end Erdos151.RootedColoring
