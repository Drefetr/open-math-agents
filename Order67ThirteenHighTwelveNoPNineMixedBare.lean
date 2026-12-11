import Order67ThirteenHighTwelveNoPNineMixedTriangleEight
import Order67ThirteenHighTwelveNoPNineMixedTriangleTerminal

/-! The two mixed triangle contradictions make all mixed edges bare. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_nine_mixed_bare
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (huv : G.Adj u v) : Bare G u v := by
  refine ⟨huv,?_⟩
  rintro ⟨w,hwu,hwv⟩
  have hwH : w ∈ H := by
    by_contra hw
    have h := rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hu8 hw hwu.symm
    exact h.2 ⟨v,huv.symm,hwv.symm⟩
  by_cases hw8 : spokes G H w = 8
  · exact rank_twelve_no_p_nine_two_eight_mixed_triangle_impossible ctx hH hAlpha hP h9
      hu hu8 hv hv8 hwH hw8 huv hwu.symm hwv
  · exact rank_twelve_no_p_nine_two_exterior_triangle_impossible ctx hH hAlpha hP h9
      hu hu8 hv hv8 hwH hw8 huv hwu.symm hwv.symm

#print axioms rank_twelve_no_p_nine_mixed_bare
end Erdos151.Order67
