import Order67ThirteenHighTwelveNoPSixReduction
import Order67ThirteenHighTwelveNoPSixZeroComplete

/-! Exclude count six in the original rank-twelve graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_p_six_exclude_one : SixReduction.Exclude 1 := by
  intro G H ctx hH hAlpha hP hCount hOne u v huH hu8 hvH hv8 huv
  exact rank_twelve_no_p_six_one_isolate_mixed_impossible_round4
    ctx hH hAlpha hP hCount hOne huH hu8 hvH hv8 huv

open Classical in
theorem rank_twelve_no_p_six_exclude_zero : SixReduction.Exclude 0 := by
  intro G H ctx hH hAlpha hP hCount hZero u v huH hu8 hvH hv8 huv
  have hAll (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) : bareContacts G H x = 1 := by
    have hCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP hx hx8
    by_contra hn
    have hNone : bareContacts G H x = 0 := by omega
    have hPos : 0 < (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hx8,hNone⟩⟩
    omega
  exact rank_twelve_no_p_six_zero_eight_spoke_impossible ctx hH hAlpha hP hCount hAll

open Classical in
theorem thirteen_high_rank_twelve_eight_spoke_count_le_five
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun x => spokes G H x = 8)).card ≤ 5 :=
  SixReduction.at_most_five_of_zero_one rank_twelve_no_p_six_exclude_zero rank_twelve_no_p_six_exclude_one
    hG hHigh hNo14 hAlpha

#print axioms rank_twelve_no_p_six_exclude_one
#print axioms rank_twelve_no_p_six_exclude_zero
#print axioms thirteen_high_rank_twelve_eight_spoke_count_le_five
end Erdos151.Order67
