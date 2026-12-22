import Order67ThirteenHighTwelveNoPSixTenSevenTerminalCompanionRound4

/-! An inactive ten-six anchor saturates the marked terminal budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_terminal_saturated_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) (hvJ : v ∉ J)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hR : 5 ≤ bareContacts G (J \ H) v)
    (hq : q ∈ J ∩ H) (hq6 : spokes G H q = 6) :
    let U := H.filter fun y => spokes G H y = 8
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 1 ∧
    bareContacts G (J \ H) v = 5 ∧ bareRemainingExcess G H J v = 0 ∧
    (∑ y ∈ (H \ J).erase v,
      (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0 := by
  intro U
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  have hEach := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hq
  change 7 - spokes G H q ≤ δ at hEach
  have hF : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hJ12
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hvH hvJ hF
  change 84 + U.card + bareContacts G (J \ H) v + δ + bareRemainingExcess G H J v +
    (∑ y ∈ (H \ J).erase v, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
    5 * J.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * (J ∩ U).card at hMark
  rw [if_neg (show spokes G H v ≠ 8 by omega),show U.card = 6 from h6,hJ12,show (J ∩ U).card = 5 from hK5] at hMark
  exact ⟨by omega,by omega,by omega,by omega⟩

#print axioms rank_twelve_no_p_six_ten_seven_terminal_saturated_round4
end Erdos151.Order67
