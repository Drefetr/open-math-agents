import order67_lean.master.LateMatching
import order67_lean.master.LateSaturate
import order67_lean.master.LateMax

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

abbrev FourteenCensus := Census 14 upperMatrices

theorem catalogue_of_census (h : FourteenCensus) (G : Host) : Catalogue G := by
  intro k D d b c
  obtain ⟨r,m,a,s⟩ := labelled _ h k d b c
  exact upper_complete m G D b c ⟨a.f,a.inj,a.ran⟩ s

theorem finalCaps {G : Host} (h : FourteenCensus) (q : DisjointCase G) : RegionCaps G :=
  caps (catalogue_of_census h G) q

end Erdos151.Order67.Master.Region14
