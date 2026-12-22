import Order67ThirteenHighTwelveNoPLargeCone

/-! An exact twelve-vertex cone terminal has a short explicit crossing allowance. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_large_cone_terminal_budget
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hRet : bareContacts G (J \ H) u = 5) :
    let U := H.filter (fun x => spokes G H x = 8)
    let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    let Y := (H \ J).erase u
    let q (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
    U.card + 2 + δ + bareRemainingExcess G H J u + (∑ y ∈ Y, q y) ≤ 2 * (J ∩ U).card := by
  intro U δ Y q
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have h := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ huH huJ hFloor
  change 84 + U.card + bareContacts G (J \ H) u + δ + bareRemainingExcess G H J u + (∑ y ∈ Y, q y) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at h
  rw [hJ12,hRet,if_pos hu8] at h
  omega

#print axioms rank_twelve_no_p_large_cone_terminal_budget
end Erdos151.Order67
