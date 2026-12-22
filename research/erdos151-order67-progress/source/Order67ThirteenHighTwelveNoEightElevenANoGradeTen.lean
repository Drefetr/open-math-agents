import Order67ThirteenHighTwelveNoEightElevenAExternalNeighborCount
import Order67ThirteenHighTwelveNoEightElevenAVMissesP

/-! Eleven A highs exclude a grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_eleven_a_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hAsub : A ⊆ H := filter_subset _ _
  have hpA : p ∉ A := by intro hp; have := (mem_filter.mp hp).2.1; omega
  have hA11' : A.card = 11 := hA11
  have hOut2 : (H \ A).card = 2 := by rw [card_sdiff_of_subset hAsub, hH, hA11']
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpA⟩
  have hErase : ((H \ A).erase p).card = 1 := by rw [card_erase_of_mem hpOut, hOut2]
  obtain ⟨q, hqOut⟩ := card_pos.mp (by omega : 0 < ((H \ A).erase p).card)
  have hqp : q ≠ p := (mem_erase.mp hqOut).1
  have hqH : q ∈ H := (mem_sdiff.mp (mem_erase.mp hqOut).2).1
  have hqA : q ∉ A := (mem_sdiff.mp (mem_erase.mp hqOut).2).2
  obtain ⟨a, haA, haq⟩ := rank_twelve_no_eight_eleven_a_other_high_meets_a c hH hAlpha hSpokes hA11 hpH hp10 hqH hqp hqA hvH hv9 hv7
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have hProfile := rank_twelve_no_eight_eleven_a_active_non_p_profile c hH hAlpha hSpokes hA11 hpH hp10 hqH hqp hqA haH haType.1 haType.2 haq
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  obtain ⟨d, hBudget, hDef⟩ := rank_twelve_no_eight_eleven_a_terminal_deficit_budget c hH hAlpha hSpokes hA11 hpH hqH hqp.symm hpA hqA
  change spokes G H p + spokes G H q + 2 + (∑ z ∈ A, d z) ≤ 22 at hBudget
  let Np := A.filter (Bare G p)
  let Nq := A.filter (Bare G q)
  have hpRow5 : (bareRow G p ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1; omega
  have hpN := eleven_a_external_high_neighbor_count (G := G) hH hA11' hAsub hpH hqH hqp.symm hpA hqA
  change (bareRow G p ∩ H).card ≤ Np.card + 1 ∧
    (¬ Bare G p q → (bareRow G p ∩ H).card ≤ Np.card) at hpN
  have hpLower : 4 ≤ Np.card := by omega
  have hpDef : ∀ z ∈ Np, 2 ≤ d z := by
    intro z hz
    have hzA := (mem_filter.mp hz).1
    have hzp := hSym p z (mem_filter.mp hz).2
    have hd := hDef z hzA p hpH hzp
    omega
  have hpSum : 2 * Np.card ≤ ∑ z ∈ Np, d z := by
    have hs := sum_le_sum hpDef
    rw [sum_const, smul_eq_mul] at hs
    omega
  have hSubp : Np ⊆ A := filter_subset _ _
  have hSubq : Nq ⊆ A := filter_subset _ _
  have hpInA : (∑ z ∈ Np, d z) ≤ ∑ z ∈ A, d z :=
    sum_le_sum_of_subset_of_nonneg hSubp (by intros; omega)
  by_cases hpqBare : Bare G p q
  . have hq6 : spokes G H q = 6 := by
      rcases hProfile with hV | hD
      . exact False.elim ((rank_twelve_no_eight_eleven_a_external_v_misses_p hpH hp10 hqH hV.1 hV.2 haH haType.1 haq) hpqBare)
      . exact hD.2
    have hq9 : bareDegree G q = 9 := by rcases hProfile with hV | hD <;> omega
    have hqRow3 : (bareRow G q ∩ H).card = 3 := by
      have hc := (bare_row_cut (G := G) (H := H) q).1; omega
    have hqN := eleven_a_external_high_neighbor_count (G := G) hH hA11' hAsub hqH hpH hqp hqA hpA
    change (bareRow G q ∩ H).card ≤ Nq.card + 1 ∧
      (¬ Bare G q p → (bareRow G q ∩ H).card ≤ Nq.card) at hqN
    have hqLower : 2 ≤ Nq.card := by omega
    have hqDef : ∀ z ∈ Nq, 1 ≤ d z := by
      intro z hz
      have hd := hDef z (mem_filter.mp hz).1 q hqH (hSym q z (mem_filter.mp hz).2)
      omega
    have hqSum : Nq.card ≤ ∑ z ∈ Nq, d z := by
      have hs := sum_le_sum hqDef
      rw [sum_const, smul_eq_mul] at hs
      omega
    have hDisj : Disjoint Np Nq := by
      apply Finset.disjoint_left.mpr
      intro z hzP hzQ
      have hzA := (mem_filter.mp hzP).1
      have hzType := (mem_filter.mp hzA).2
      exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hqH (by omega) hqp.symm
        (mem_filter.mp hzA).1 hzType.1 hzType.2 (hSym p z (mem_filter.mp hzP).2) (hSym q z (mem_filter.mp hzQ).2)
    have hBoth : (∑ z ∈ Np, d z) + (∑ z ∈ Nq, d z) ≤ ∑ z ∈ A, d z := by
      have hu := sum_le_sum_of_subset_of_nonneg (s := Np ∪ Nq) (t := A) (f := d)
        (union_subset hSubp hSubq) (by intros; omega)
      rwa [sum_union hDisj] at hu
    omega
  . have hpLower5 : 5 ≤ Np.card := by have hh := hpN.2 hpqBare; omega
    rcases hProfile with hV | hD <;> omega

#print axioms rank_twelve_no_eight_eleven_a_no_grade_ten
end Erdos151.Order67
