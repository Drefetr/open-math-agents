import Order67ThirteenHighElevenMultipleHubFourFourCommonDUnique
/-! A (10,6) high cannot have four (10,6) high bare neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_ten_six_not_all_high_spokes_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6)
    (hAll : ∀ x ∈ H.filter (Bare G u), bareDegree G x = 10 ∧ spokes G H x = 6) : False := by
  let A := bareRow G u
  let S := H.filter (Bare G u)
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hEq : A ∩ H = S := by ext x; simp [A,S,bareRow,and_comm]
  have hS4 : S.card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    rw [hEq,hu10,hu6] at hh
    omega
  have hLow6 : (A \ H).card = 6 := by
    have hh := card_sdiff_add_card_inter A H
    rw [hEq,hA10,hS4] at hh
    omega
  have hHigh : (∑ x ∈ S, bareDegree G x) = 40 := by
    calc
      _ = ∑ _x ∈ S, (10 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact (hAll x hx).1
      _ = 40 := by simp [hS4]
  have hLow := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLow6] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hUpper : (∑ x ∈ A, bareDegree G x) ≤ 70 := by omega
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hContact : bareContacts G A u = 10 := by
    have he : A.filter (Bare G u) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (A.filter (Bare G u)).card = 10
    rw [he,hA10]
  have hEx := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huA⟩)
  rw [hContact] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLoc hA10
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  obtain ⟨_,_,_,hKeep,hCount,_,_,_,_⟩ := rank_eleven_zero_eights_ten_six_successor_profile c hH hAlpha hZero huH hu10 hu6 hJ hChain
  have hSub : S ⊆ (J ∩ H).filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hx,(mem_filter.mp hx).1⟩,hAll x hx⟩
  have hh := card_le_card hSub
  omega
#print axioms rank_eleven_ten_six_not_all_high_spokes_ten_six
end Erdos151.Order67
