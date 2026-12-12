import Order67ThirteenHighTwelveNoPSixTenSevenTerminalSaturatedRound4

/-! Each omitted nonmark is crossed twice by selected highs at the saturated terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_terminal_crosses_nonmarks_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) (hvJ : v ∉ J)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hR : 5 ≤ bareContacts G (J \ H) v)
    (hq : q ∈ J ∩ H) (hq6 : spokes G H q = 6) :
    let U := H.filter fun y => spokes G H y = 8
    ∀ z ∈ (H \ J).erase v, z ∉ U → 2 ≤ bareContacts G (J ∩ H) z := by
  intro U z hz hzU
  have hSat := rank_twelve_no_p_six_ten_seven_terminal_saturated_round4
    ctx hH hAlpha hP h6 hJ hLocal hJ12 hvH hv7 hvJ hK5 hR hq hq6
  have hZero := hSat.2.2.2
  have hEach := single_le_sum (s := (H \ J).erase v)
    (f := fun y => 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))
    (fun _ _ => Nat.zero_le _) hz
  change (∑ y ∈ (H \ J).erase v,
    (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0 at hZero
  rw [if_neg hzU] at hEach
  omega

#print axioms rank_twelve_no_p_six_ten_seven_terminal_crosses_nonmarks_round4
end Erdos151.Order67
