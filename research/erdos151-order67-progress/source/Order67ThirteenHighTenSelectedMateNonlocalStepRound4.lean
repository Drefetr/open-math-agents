import Order67ThirteenHighTenSelectedMateNonlocalSevenRound4
/-! The actual ordinary enlargement step at a nonlocal (9,5) center. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
open Erdos151.Order67.AtMostFiveHigh (ordinaryContacts oneContact)
open Classical in
theorem thirteen_ten_nonlocal_y_actual_successor_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hHigh : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hyGrade : bareDegree G y = 9) (hySpokes : spokes G H y = 5)
    (hNonlocal : ¬ OrdinaryLocal G (bareRow G y)) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementStep G (bareRow G y) K ∧
      y ∉ K ∧ 3 ≤ bareContacts G (K ∩ H) y ∧
      5 ≤ (K ∩ H).card ∧ (K ∩ H).card ≤ 6 ∧
      69 - 5 * (10 - (K ∩ H).card) ≤ ∑ x ∈ K ∩ H, bareDegree G x := by
  classical
  let A := bareRow G y
  have hAcard : A.card = 9 := (bare_row_card y).trans hyGrade
  have hAind : G.IsIndepSet A := bare_row_independent y
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hKcard : K.card = 10 := by rw [hStep.size, hAcard]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hKcard.trans hAlpha.symm)
  have hKeepA : 8 ≤ (A ∩ K).card := by
    have hpart := card_sdiff_add_card_inter A K
    rw [hAcard] at hpart
    have hlost : (A \ K).card ≤ 1 := hStep.lost
    omega
  have hyK : y ∉ K := by
    intro hyK
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (A ∩ K).card)
    have hzA : z ∈ A := (mem_inter.mp hz).1
    have hzK : z ∈ K := (mem_inter.mp hz).2
    have hzy : Bare G y z := (mem_filter.mp hzA).2
    exact hK hyK hzK hzy.1.ne hzy.1
  have hYContacts : 8 ≤ bareContacts G K y := by
    have hsub : A ∩ K ⊆ K.filter (Bare G y) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
    change 8 ≤ (K.filter (Bare G y)).card
    exact hKeepA.trans (card_le_card hsub)
  have hAhigh : (A ∩ H).card = 4 := by
    have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
    omega
  have hALow : (A \ H).card = 5 := by
    have h := card_sdiff_add_card_inter A H
    rw [hAcard, hAhigh] at h
    omega
  have hRetainedOldHigh : 3 ≤ ((A ∩ K) ∩ H).card := by
    have hParts := card_sdiff_add_card_inter (A ∩ K) H
    have hLowPart : ((A ∩ K) \ H).card ≤ 5 := by
      have hsub : (A ∩ K) \ H ⊆ A \ H := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
      exact (card_le_card hsub).trans (le_of_eq hALow)
    omega
  have hRetainedContacts : 3 ≤ bareContacts G (K ∩ H) y := by
    have hsub : ((A ∩ K) ∩ H) ⊆ (K ∩ H).filter (Bare G y) := by
      intro x hx
      have hxA : x ∈ A := (mem_inter.mp (mem_inter.mp hx).1).1
      have hxK : x ∈ K := (mem_inter.mp (mem_inter.mp hx).1).2
      have hxH : x ∈ H := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxK, hxH⟩, (mem_filter.mp hxA).2⟩
    change 3 ≤ ((K ∩ H).filter (Bare G y)).card
    exact hRetainedOldHigh.trans (card_le_card hsub)
  let t := (K ∩ H).card
  have hWidthU : t ≤ 6 := by
    have hstepWidth := AtMostFiveHigh.step_high_bound (H := H) hStep
    rw [hAhigh] at hstepWidth
    dsimp [t]
    omega
  have hExcess : 6 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have hYout : y ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hyK⟩
    have hOne := single_le_sum (s := univ \ K)
      (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _) hYout
    have hYex : 6 ≤ bareContacts G K y - 2 := by omega
    exact hYex.trans hOne
  have hRawEq :
      (∑ x ∈ K, bareDegree G x) =
        effective G K + ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have h := bareDegree_sum_eq_effective_add_excess hK
    change (∑ x ∈ K, bareDegree G x) =
      effective G K + ∑ z ∈ univ \ K, (bareContacts G K z - 2) at h
    exact h
  have hRawLower : 69 ≤ ∑ x ∈ K, bareDegree G x := by
    have hFloor := effective_floor_at_local_ten hG hNo14 hK hKlocal hKcard
    change 63 ≤ effective G K at hFloor
    rw [hRawEq]
    omega
  have hLowSum : ∑ x ∈ K \ H, bareDegree G x ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := K \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  have hCardSplit : (K \ H).card + t = 10 := by
    have h := card_sdiff_add_card_inter K H
    dsimp [t] at h ⊢
    rw [hKcard] at h
    exact h
  have hsumRaw :
      (∑ x ∈ K, bareDegree G x) =
        (∑ x ∈ K \ H, bareDegree G x) + ∑ x ∈ K ∩ H, bareDegree G x := by
    have hsum := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    have hDiff : K \ (K ∩ H) = K \ H := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hDiff] at hsum
    exact hsum.symm
  have hHighSumLower : 69 - 5 * (10 - t) ≤ ∑ x ∈ K ∩ H, bareDegree G x := by
    have hLowCard : (K \ H).card = 10 - t := by omega
    rw [hsumRaw] at hRawLower
    rw [hLowCard] at hLowSum
    omega
  have hWidthL : 5 ≤ t := by
    by_contra! hSmall
    have hHi : ∑ x ∈ K ∩ H, bareDegree G x ≤ 9 * t := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K ∩ H) (fun x hx => hHigh x (mem_inter.mp hx).2)
    have hRawUpper :
        (∑ x ∈ K, bareDegree G x) ≤ 9 * t + 5 * (K \ H).card := by
      rw [hsumRaw]
      omega
    have : 69 ≤ 9 * t + 5 * (K \ H).card := le_trans hRawLower hRawUpper
    omega
  refine ⟨K, hK, hKcard, hKlocal, hStep, hyK, hRetainedContacts, ?_, hWidthU, ?_⟩
  · dsimp [t] at hWidthL
    exact hWidthL
  · exact hHighSumLower


#print axioms thirteen_ten_nonlocal_y_actual_successor_round4
end Erdos151.Order67.ElevenHighThirteen
