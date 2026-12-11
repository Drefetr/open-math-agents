import Order67ThirteenHighElevenEightBudget

/-! Rank-eleven raw bounds in terms of the seven-spoke deficit. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_pointwise_raw_deficit_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hvH : v ∈ H) : bareDegree G v ≤ 9 + (7 - spokes G H v) := by
  by_cases hv8 : spokes G H v = 8
  · have hc := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha hvH hv8
    obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) v
    rw [hRow] at hCut
    change bareContacts G H v + spokes G H v = bareDegree G v at hCut
    omega
  · have hc := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha hvH hv8
    omega

open Classical in
theorem rank_eleven_raw_deficit_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    ∑ v ∈ I, bareDegree G v ≤ 5 * I.card + 4 * (I ∩ H).card + (∑ v ∈ I ∩ H, (7 - spokes G H v)) := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 + (7 - spokes G H v) :=
    rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_inter.mp hv).2
  have hHi := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  have hLo := sum_le_sum (s := I \ H) (g := fun _ => 5) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : I ∩ H ⊆ I)
  rw [sdiff_inter_self_left] at hPart
  have hCards := card_sdiff_add_card_inter I H
  change _ ≤ (I ∩ H).card * 9 + (∑ v ∈ I ∩ H, (7 - spokes G H v)) at hHi
  omega

#print axioms rank_eleven_raw_deficit_cap
end Erdos151.Order67
