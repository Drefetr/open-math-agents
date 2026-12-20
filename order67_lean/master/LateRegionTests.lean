import order67_lean.master.LateEleven
import order67_lean.master.LateCaps

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

/-- Remaining finite cover in TwoBare.cpp. It considers the intersection
of two independently maximal carved graphs. Only the two new vertices
must obey a degree bound here. The compulsory-edge proof supplies the
contradiction at an existing vertex. -/
def PairCensus := ∀ e P A B W, Quad.Combined e P A B W →
  ∃ t ∈ Quad.survivors, Nonempty (Quad.Bounded e W t)

theorem disjoint_of_census (h : PairCensus) (G : Host) : DisjointCase G := by
  intro k Z x y z w b
  obtain ⟨e,H,r⟩ := Quad.model k b
  obtain ⟨P,A,B,W,d,s⟩ := r.combine
  obtain ⟨t,m,⟨v⟩⟩ := h e P A B W d
  obtain ⟨u⟩ := v.smaller s
  exact Quad.overloaded m _ _ r u

theorem fromTests (h : FourteenCensus) (p : PairCensus) (G : Host) : RegionCaps G :=
  finalCaps h (disjoint_of_census p G)

end Erdos151.Order67.Master.Region14
