import Order67ThirteenHighElevenFourGradeCap

/-! Raw and deficit budgets with four isolated eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_four_eights_raw_discount
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) :
    let S := J ∩ H
    let V := J ∩ isolates G H
    let P := S.filter (fun x => bareDegree G x = 10)
    (∑ x ∈ J, bareDegree G x) + V.card ≤ 5 * J.card + 4 * S.card + P.card ∧
      2 * P.card ≤ sevenDeficit G H J ∧ P.card + V.card ≤ S.card := by
  intro S V P
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl isolates_subset
  have hPsub : P ⊆ S := filter_subset _ _
  have hPdis : Disjoint P V := disjoint_left.mpr (by
    intro x hx hxV
    have h8 := rank_eleven_four_eights_grade_eight c hH hAlpha hMany (mem_inter.mp hxV).2
    have h10 := (mem_filter.mp hx).2
    omega)
  have hPV := card_le_card (union_subset hPsub hVS)
  rw [card_union_of_disjoint hPdis] at hPV
  have hB (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ V then 1 else 0) ≤ 9 + (if x ∈ P then 1 else 0) := by
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have h11 := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn11 := rank_eleven_four_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
    by_cases hv : x ∈ V
    · have h8 := rank_eleven_four_eights_grade_eight c hH hAlpha hMany (mem_inter.mp hv).2
      rw [if_pos hv]
      omega
    · rw [if_neg hv]
      by_cases h10 : bareDegree G x = 10
      · rw [if_pos (mem_filter.mpr ⟨hx,h10⟩ : x ∈ P),h10]
      · rw [if_neg (fun h : x ∈ P => h10 (mem_filter.mp h).2)]
        omega
  have hD (x : Fin 67) (hx : x ∈ P) : 2 ≤ 7 - spokes G H x := by
    obtain ⟨hxS,hx10⟩ := mem_filter.mp hx
    have hh := rank_eleven_four_eights_grade_ten_spokes_le_five c hH hAlpha hMany (mem_inter.mp hxS).2 hx10
    omega
  have hDef := sum_le_sum hD
  rw [sum_const,smul_eq_mul] at hDef
  have hDefLe := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x) hPsub
    (fun _ _ _ => Nat.zero_le _)
  have hUpper := sum_le_sum hB
  have hF {A : Finset (Fin 67)} (h : A ⊆ S) : S.filter (fun x => x ∈ A) = A :=
    ext fun x => by
      simp only [mem_filter]
      exact ⟨And.right,fun hx => ⟨h hx,hx⟩⟩
  rw [sum_add_distrib, sum_add_distrib, sum_const,smul_eq_mul,←sum_filter,←sum_filter,
    hF hVS,hF hPsub,sum_const,smul_eq_mul,sum_const,smul_eq_mul,mul_one,mul_one] at hUpper
  have hL := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hCards := card_sdiff_add_card_inter J H
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  change (J \ H).card + S.card = J.card at hCards
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSum
  change (∑ x ∈ P, (7 - spokes G H x)) ≤ sevenDeficit G H J at hDefLe
  exact ⟨by omega,by omega,hPV⟩

#print axioms rank_eleven_four_eights_raw_discount
end Erdos151.Order67
