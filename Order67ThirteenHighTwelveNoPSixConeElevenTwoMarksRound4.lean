import Order67ThirteenHighTwelveNoPSixNoGradeElevenRound4
import Order67ThirteenHighTwelveNoPSixConeElevenShapeRound4

/-! Once eleven- and twelve-grades are excluded, an eleven-terminal chooses exactly two marks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_cone_eleven_two_marks_round4
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI11 : I.card = 11) (hW : (I ∩ H).card ≤ 5) (hR : 6 ≤ bareContacts G (I \ H) u) :
    let U := H.filter fun y => spokes G H y = 8
    (I ∩ U).card = 2 ∧ (∑ x ∈ I ∩ H, (7 - spokes G H x)) = 0 := by
  intro U
  let S := I ∩ H
  let T := I ∩ U
  let E := S \ T
  have hTS : T ⊆ S := inter_subset_inter_left (filter_subset _ _)
  have hShape := rank_twelve_no_p_six_cone_eleven_shape_round4 ctx hH hAlpha hP h6 huH hu8 hI hLocal hI11 hW hR
  change (T.card = 2 ∨ T.card = 3) ∧ (∑ x ∈ I, bareDegree G x) = 78 ∧ _ at hShape
  have hs5 : S.card = 5 := rank_twelve_no_p_six_cone_eleven_width_round4 ctx hH hAlpha hP h6 huH hu8 hI hLocal hI11 hW hR
  have hT (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    omega
  have hE (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hh := (bare_degree_le_independence_number G x).trans_eq hAlpha
    by_contra! hn
    have h11 : bareDegree G x ≠ 11 := fun h => rank_twelve_no_p_six_excludes_grade_eleven_round4 ctx hH hAlpha hP h6 hxH h
    have h12 : bareDegree G x ≠ 12 := fun h => rank_twelve_no_p_six_excludes_grade_twelve_round4 ctx hH hAlpha hP h6 hxH h
    omega
  have h1 := sum_le_sum (s := T) hT
  have h2 := sum_le_sum (s := E) hE
  rw [sum_const,smul_eq_mul] at h1 h2
  have hEC := card_sdiff_add_card_inter S T
  rw [inter_eq_right.mpr hTS] at hEC
  change E.card + T.card = S.card at hEC
  have hPart := sum_sdiff (f := bareDegree G) hTS
  change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hPart
  have hB := ctx.raw_partition_bound I
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hB
  have hSize := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hSize
  have hk2 : T.card = 2 := by rcases hShape.1 with h | h <;> omega
  have hDef := rank_twelve_no_p_six_cone_deficit_round4 ctx hH hAlpha hP h6 huH hu8 hI hLocal (Or.inl ⟨hR,hI11⟩)
  change (I ∩ U).card ≤ 5 ∧ ((I.card = 11 → _ + 4 ≤ 2 * T.card) ∧ _) at hDef
  have hd := hDef.2.1 hI11
  exact ⟨hk2,by omega⟩

#print axioms rank_twelve_no_p_six_cone_eleven_two_marks_round4
end Erdos151.Order67
