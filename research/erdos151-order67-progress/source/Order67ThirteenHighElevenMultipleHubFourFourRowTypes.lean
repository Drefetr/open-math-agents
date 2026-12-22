import Order67ThirteenHighElevenMultipleHubFourFourOverlapBudget
/-! A saturated three-spoke row has four (10,6) spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_four_hub_saturated_row_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hpq : p ≠ q)
    (hC5 : ((H.filter (Bare G p)).filter (Bare G q)).card = 5) :
    ∀ x ∈ H.filter (Bare G p), (bareDegree G x = 9 ∧ spokes G H x = 7) ∨ (bareDegree G x = 10 ∧ spokes G H x = 6) := by
  let A := bareRow G p
  let S := H.filter (Bare G p)
  let E := S.filter (fun x => 7 - spokes G H x = 1)
  obtain ⟨_,hEqCase⟩ := rank_eleven_four_spoke_hubs_overlap_budget c hH hAlpha hpH hp11 hp4 hqH hq11 hpq
  obtain ⟨hDef,hRaw⟩ := hEqCase hC5
  change (∑ x ∈ S, (7 - spokes G H x)) = 3 at hDef
  change (∑ x ∈ A, bareDegree G x) = 86 at hRaw
  have hA11 : A.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hEq : A ∩ H = S := by ext x; simp [A,S,bareRow,and_comm]
  have hS7 : S.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hh
    rw [hEq,hp11,hp4] at hh
    omega
  have hLowCard : (A \ H).card = 4 := by
    have hh := card_sdiff_add_card_inter A H
    rw [hEq,hA11,hS7] at hh
    omega
  have hLow := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLowCard] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + (7 - spokes G H x) :=
    rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_filter.mp hx).1
  have hUpper := sum_le_sum (s := S) hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul,hS7,hDef] at hUpper
  have hHighEq : (∑ x ∈ S, bareDegree G x) = 66 := by omega
  have hSumEq : (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (9 + (7 - spokes G H x)) := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,hS7,hDef,hHighEq]
  have hExact (x : Fin 67) (hx : x ∈ S) : bareDegree G x = 9 + (7 - spokes G H x) :=
    (sum_eq_sum_iff_of_le hEach).mp hSumEq x hx
  have hDefLe (x : Fin 67) (hx : x ∈ S) : 7 - spokes G H x ≤ 1 := by
    have hxH := (mem_filter.mp hx).1
    have hxle : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    have hxne11 : bareDegree G x ≠ 11 := by
      intro hx11
      exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hxH hx11 (mem_filter.mp hx).2
    have he := hExact x hx
    omega
  intro x hx
  change x ∈ S at hx
  have hRawx := hExact x hx
  have hDefx := hDefLe x hx
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hSp7 : spokes G H x ≤ 7 := by
    have hh := c.spokesCap x (mem_filter.mp hx).1
    by_contra hn
    have hi : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,by omega⟩⟩
    omega
  by_cases h : 7 - spokes G H x = 0
  · left; constructor <;> omega
  · right; constructor <;> omega
#print axioms rank_eleven_four_hub_saturated_row_types
end Erdos151.Order67
