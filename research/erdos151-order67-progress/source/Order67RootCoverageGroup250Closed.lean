import Order67RootCoverageGroup250Certificate
import Order67RootCoverageGroup250Partitions
import Order67RootCoverageGroup250Refinement

/-! A closed kernel proof excluding the ambient branch at outside topology 250. -/
namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
variable {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}

/-- An ambient rooted topology-250 graph is impossible. Its global support
forces one of the 62 checked side-mask partitions. All eight represented
high graphs contradict the physical XII raw budget. -/
theorem no_ambient
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    (hIndK : G.IsIndepSet K) (hLocalK : OrdinaryLocal G K) (hSizeK : K.card = 12) : False := by
  apply no_ambient_of_orbit_coverage h bounds hRoot hIndK hLocalK hSizeK
  intro R selected rank hw
  obtain ⟨hShape, hDisjoint, hCount⟩ := group250_global_structure hw
  exact represented_of_disjoint_side_masks hw.sorted hShape hDisjoint hCount

end Erdos151.Order67.RootCoverageGroup250
