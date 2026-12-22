import Order67ThirteenHighTwelveNoPSixTenSevenOneLeafInactiveNeighborRound4

/-! A ten-seven high has only one inactive high bare neighbor once its marked and ten-seven neighbors are fixed. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_inactive_neighbor_unique_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {q p u d e : Fin 67}
    (hq10 : bareDegree G q = 10) (hq7 : spokes G H q = 7)
    (hpH : p ∈ H) (hp7 : spokes G H p = 7) (hqp : Bare G q p)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hqu : Bare G q u)
    (hdH : d ∈ H) (hd6 : spokes G H d = 6) (hqd : Bare G q d)
    (heH : e ∈ H) (he6 : spokes G H e = 6) (hqe : Bare G q e) : d = e := by
  by_contra hde
  have hpu : p ≠ u := by intro hh; subst u; omega
  have hpd : p ≠ d := by intro hh; subst d; omega
  have hpe : p ≠ e := by intro hh; subst e; omega
  have hud : u ≠ d := by intro hh; subst d; omega
  have hue : u ≠ e := by intro hh; subst e; omega
  let F : Finset (Fin 67) := {p,u,d,e}
  have hF : F.card = 4 := by simp [F,hpu,hpd,hpe,hud,hue,hde]
  have hSub : F ⊆ H.filter (Bare G q) := by
    intro x hx
    simp only [F,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hpH,hqp⟩
    · exact mem_filter.mpr ⟨huH,hqu⟩
    · exact mem_filter.mpr ⟨hdH,hqd⟩
    · exact mem_filter.mpr ⟨heH,hqe⟩
  have hh := card_le_card hSub
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) q).1
  have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) q).2
  rw [hRow] at hCut
  change F.card ≤ bareContacts G H q at hh
  omega

#print axioms rank_twelve_no_p_six_ten_seven_inactive_neighbor_unique_round4
end Erdos151.Order67
