import Order67ThirteenHighElevenMultipleHubThreeFourNoCommonTen
/-! A four-spoke eleven hub has at most five common high spokes with a second hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_four_spoke_hubs_overlap_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hpq : p ≠ q) :
    let S := H.filter (Bare G p)
    let C := S.filter (Bare G q)
    C.card ≤ 5 ∧ (C.card = 5 → (∑ x ∈ S, (7 - spokes G H x)) = 3 ∧
      (∑ x ∈ bareRow G p, bareDegree G x) = 86) := by
  let A := bareRow G p
  let S := H.filter (Bare G p)
  let C := S.filter (Bare G q)
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hA11 : A.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent p
  have hpA : p ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hqA : q ∉ A := fun h => (rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hqH hq11) (mem_filter.mp h).2
  have hEq : A ∩ H = S := by ext x; simp [A,S,bareRow,and_comm]
  have hHub := (rank_eleven_zero_grade_eleven_center_profile c hH hAlpha hZero hpH hp11 hEq).1
  unfold sevenDeficit at hHub
  rw [hEq,hp4] at hHub
  have hS : S.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hh
    rw [hEq,hp11,hp4] at hh
    omega
  have hLowCard : (A \ H).card = 4 := by
    have hh := card_sdiff_add_card_inter A H
    rw [hEq,hA11,hS] at hh
    omega
  have hHi := sum_le_sum (s := S) (fun x hx => rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_filter.mp hx).1)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hS] at hHi
  have hLow := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLowCard] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hCap : (∑ x ∈ A, bareDegree G x) ≤ 86 := by omega
  have hPairOut : ({p,q} : Finset (Fin 67)) ⊆ univ \ A := by simp [insert_subset_iff,hpA,hqA]
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G A x - 2)
    hPairOut (fun _ _ _ => Nat.zero_le _)
  simp [hpq] at hEx
  have hpContact : bareContacts G A p = 11 := by
    have he : A.filter (Bare G p) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (A.filter (Bare G p)).card = 11
    rw [he,hA11]
  have hCsub : C ⊆ A.filter (Bare G q) := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hxS).2⟩,(mem_filter.mp hx).2⟩
  have hqContact := card_le_card hCsub
  change C.card ≤ bareContacts G A q at hqContact
  rw [hpContact] at hEx
  have hLocal := ordinary_local_of_maximum_independent hAind (hA11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hAind hLocal hA11
  change 74 ≤ effective G A at hEff
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  have hC5 : C.card ≤ 5 := by omega
  have hEqCase : C.card = 5 → (∑ x ∈ S, (7 - spokes G H x)) = 3 ∧ (∑ x ∈ A, bareDegree G x) = 86 := by
    intro hh
    constructor <;> omega
  exact ⟨hC5,hEqCase⟩
#print axioms rank_eleven_four_spoke_hubs_overlap_budget
end Erdos151.Order67
