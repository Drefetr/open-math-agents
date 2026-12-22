import Order67ThirteenHighTenExteriorPivotFullLedgerTerra

/-! A retained grade-eight pivot forces a high-grade terminal. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open scoped Classical

theorem eight_pivot_terminal_high_grade_floor {G : SimpleGraph (Fin 67)}
    {H I : Finset (Fin 67)} {y : Fin 67} (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (hSize : e.J.card=10) (hWidth : e.width=4) (hyH : y∈H) (hyOut : y∉e.J)
    (hy8 : bareDegree G y=8) (hRetain : bareDegree G y≤bareContacts G e.J y+1) :
    38 ≤ ∑ z∈e.J∩H,bareDegree G z := by
  have hFloor : e.floor=63 := by simp [Endpoint.floor,hSize]
  have hRoot := e.raw_root_floor ctx hyH hyOut
  change e.floor+(bareContacts G e.J y-2)+e.lowExcess ≤ e.raw at hRoot
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card+∑ z∈e.J∩H,bareDegree G z at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J∩H).card=4 at hWidth
  omega

#print axioms eight_pivot_terminal_high_grade_floor
end Erdos151.Order67.RankTenJoint
