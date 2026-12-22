import Order67ThirteenHighTenSpokesSevenClose

/-!
# Thirteen highs at independence ten: the `(6,9)` successor

Under a global bare-degree bound of nine, a high `v` with six low bare spokes and
bare degree nine has a bare nine-neighbourhood `A` with three high spokes and six
low spokes.  Its bare sum is at most `3*9 + 6*5 = 57`, and `v` supplies excess
`9 - 2 = 7`, so `effective(A) <= 50 < 52` and `A` is nonlocal.  The ten successor
`K` keeps at least eight members of `A`.  A successor of width at most four would
have `effective <= 60 < 63`, so `K` has five highs; consequently it keeps all
three high spokes and at least five low spokes.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private swap_two ordinaryContacts)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The bare nine-neighbourhood of a `(6,9)` high has effective sum at most 50. -/
theorem thirteen_ten_nine_six_spoke_effective_le
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} (hv : v ∈ H) (hb : bareDegree G v = 9) (hsp : spokes G H v = 6) :
    effective G (univ.filter (Bare G v)) ≤ 50 := by
  classical
  let A := univ.filter (Bare G v)
  have hA9 : A.card = 9 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := by
    intro p hp q hq hpq hAdj
    exact (mem_filter.mp hp).2.2 ⟨q, (mem_filter.mp hq).2.1.symm, hAdj.symm⟩
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hContactsH : (A ∩ H).card = 3 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    have hbc : bareContacts G H v = 3 := by omega
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext y
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    simpa [bareContacts] using hbc
  have hContactsL : (A \ H).card = 6 := by
    have hEq : A \ H = (lows H).filter (Bare G v) := by
      ext y
      simp only [A, mem_sdiff, mem_filter, mem_univ, true_and, lows]
      tauto
    rw [hEq]
    simpa [spokes, bareContacts] using hsp
  have hBA : (∑ a ∈ A, bareDegree G a) ≤ 57 := by
    have hHighSum : (∑ a ∈ A ∩ H, bareDegree G a) ≤ 9 * (A ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := A ∩ H) (fun a ha => hB a (mem_inter.mp ha).2)
    have hLowSum : (∑ a ∈ A \ H, bareDegree G a) ≤ 5 * (A \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := A \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
    have hCut := sum_sdiff (f := bareDegree G) (show A ∩ H ⊆ A from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    omega
  have hvA2 : v ∉ A := hvA
  have hContactsA : bareContacts G A v = 9 := by
    change (A.filter (Bare G v)).card = 9
    rw [filter_eq_self.mpr (fun a ha => (mem_filter.mp ha).2), hA9]
  have hSumEq : effective G A + (∑ z ∈ univ \ A, (bareContacts G A z - 2)) =
      ∑ a ∈ A, bareDegree G a := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hAind
    change (∑ a ∈ A, bareDegree G a) = effective G A +
      ∑ z ∈ univ \ A, (bareContacts G A z - 2) at hRaw
    exact hRaw.symm
  have hCharge := single_le_sum (s := univ \ A) (f := fun z => bareContacts G A z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvA2⟩)
  have hex : 7 ≤ ∑ z ∈ univ \ A, (bareContacts G A z - 2) := by omega
  change effective G A ≤ 50
  omega

#print axioms thirteen_ten_nine_six_spoke_effective_le

open Classical in
/-- The `(6,9)` successor has five highs, keeps all three high spokes and at least
five low spokes. -/
theorem thirteen_ten_six_spoke_successor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} (hv : v ∈ H) (hb : bareDegree G v = 9) (hsp : spokes G H v = 6) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ v ∉ K ∧
      (K ∩ H).card = 5 ∧ H.filter (Bare G v) ⊆ K ∧
      5 ≤ bareContacts G (K \ H) v := by
  classical
  let A := univ.filter (Bare G v)
  have hA9 : A.card = 9 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := by
    intro p hp q hq hpq hAdj
    exact (mem_filter.mp hp).2.2 ⟨q, (mem_filter.mp hq).2.1.symm, hAdj.symm⟩
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hContactsH : (A ∩ H).card = 3 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    have hbc : bareContacts G H v = 3 := by omega
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext y
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    simpa [bareContacts] using hbc
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hAind hLoc hA9
    have hEffA : effective G A ≤ 50 :=
      thirteen_ten_nine_six_spoke_effective_le hLow hB hv hb hsp
    have h52 : 52 ≤ 50 := le_trans hFloor hEffA
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hA9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hKeepA : 8 ≤ (A ∩ K).card := by
    have hpart := card_sdiff_add_card_inter A K
    rw [hA9] at hpart
    have hlost : (A \ K).card ≤ 1 := hStep.lost
    omega
  have hKeepBare : 8 ≤ bareContacts G K v := by
    have hsub : A ∩ K ⊆ K.filter (Bare G v) := fun z hz =>
      mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
    change 8 ≤ (K.filter (Bare G v)).card
    exact hKeepA.trans (card_le_card hsub)
  have hvK : v ∉ K := by
    intro hvK
    obtain ⟨c, hc⟩ := card_pos.mp (by
      simpa [bareContacts] using (show 0 < bareContacts G K v by omega))
    exact hK hvK (mem_filter.mp hc).1 (mem_filter.mp hc).2.1.ne (mem_filter.mp hc).2.1
  have hWidthLe : (K ∩ H).card ≤ 5 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hWidthGe : 5 ≤ (K ∩ H).card := by
    by_contra! hSmall
    have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
      rw [card_sdiff_add_card_inter]; exact hK10
    have hBsum : (∑ a ∈ K, bareDegree G a) ≤
        9 * (K ∩ H).card + 5 * (K \ H).card := by
      have hHighSum : (∑ a ∈ K ∩ H, bareDegree G a) ≤ 9 * (K ∩ H).card := by
        simpa [Nat.mul_comm] using
          sum_le_sum (s := K ∩ H) (fun a ha => hB a (mem_inter.mp ha).2)
      have hLowSum : (∑ a ∈ K \ H, bareDegree G a) ≤ 5 * (K \ H).card := by
        simpa [Nat.mul_comm] using
          sum_le_sum (s := K \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
      have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
      rw [sdiff_inter_self_left] at hCut
      omega
    have hSumEqK : effective G K + (∑ z ∈ univ \ K, (bareContacts G K z - 2)) =
        ∑ a ∈ K, bareDegree G a := by
      have hRaw := bareDegree_sum_eq_effective_add_excess hK
      change (∑ a ∈ K, bareDegree G a) = effective G K +
        ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hRaw
      exact hRaw.symm
    have hCharge := single_le_sum (s := univ \ K) (f := fun z => bareContacts G K z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvK⟩)
    have hex : 6 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by omega
    have hSumBound : effective G K + (∑ z ∈ univ \ K, (bareContacts G K z - 2)) ≤
        9 * (K ∩ H).card + 5 * (K \ H).card := by
      rw [hSumEqK]; exact hBsum
    have hEff : effective G K ≤ 60 := by omega
    have h63 : 63 ≤ 60 := le_trans hFloorK hEff
    omega
  have hWidthEq : (K ∩ H).card = 5 := le_antisymm hWidthLe hWidthGe
  have hEqA : A ∩ H = H.filter (Bare G v) := by
    ext y
    simp only [A, mem_inter, mem_filter, mem_univ, true_and]
    tauto
  have hHighKeep : H.filter (Bare G v) ⊆ K := by
    rw [← hEqA]
    intro z hz
    obtain ⟨hzA, hzH⟩ := mem_inter.mp hz
    by_contra hzK
    have hAK : (A ∩ H) ∩ K ⊆ (A ∩ H).erase z := by
      intro y hy
      obtain ⟨hyAH, hyK⟩ := mem_inter.mp hy
      refine mem_erase.mpr ⟨?_, hyAH⟩
      intro hyz
      exact hzK (hyz ▸ hyK)
    have hKHA : K ∩ H ⊆ ((A ∩ H).erase z) ∪ (K \ A) := by
      intro y hy
      obtain ⟨hyK, hyH⟩ := mem_inter.mp hy
      by_cases hyA : y ∈ A
      · have hyne : y ≠ z := fun h => hzK (h ▸ hyK)
        exact mem_union_left _ (mem_erase.mpr ⟨hyne, mem_inter.mpr ⟨hyA, hyH⟩⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hyK, hyA⟩)
    have hzAH : z ∈ A ∩ H := mem_inter.mpr ⟨hzA, hzH⟩
    have hEraseCard : ((A ∩ H).erase z).card = 2 := by
      rw [card_erase_of_mem hzAH, hContactsH]
    have hdiffK : (K \ A).card ≤ 2 := by
      have hp1 : (K \ A).card + (K ∩ A).card = K.card := card_sdiff_add_card_inter K A
      have hp2 : (A \ K).card + (A ∩ K).card = A.card := card_sdiff_add_card_inter A K
      rw [inter_comm A K] at hp2
      have hsize : K.card = A.card + 1 := hStep.size
      have hlost : (A \ K).card ≤ 1 := hStep.lost
      omega
    have hle := card_le_card hKHA
    have hunion := card_union_le ((A ∩ H).erase z) (K \ A)
    omega
  have hLowKeep : 5 ≤ bareContacts G (K \ H) v := by
    have hAHK : (A ∩ H) ∩ K = A ∩ H := by
      apply Finset.inter_eq_left.mpr
      intro y hy
      exact hHighKeep (hEqA ▸ hy)
    have hAHKcard : ((A ∩ H) ∩ K).card = 3 := by
      rw [hAHK, hContactsH]
    have hsplitAK : A ∩ K = ((A \ H) ∩ K) ∪ ((A ∩ H) ∩ K) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyA, hyK⟩ := mem_inter.mp hy
        by_cases hyH : y ∈ H
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨hyA, hyH⟩, hyK⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hyA, hyH⟩, hyK⟩)
      · intro hy
        rcases mem_union.mp hy with hy | hy
        · exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hy).1).1, (mem_inter.mp hy).2⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hy).1).1, (mem_inter.mp hy).2⟩
    have hdisjAK : Disjoint ((A \ H) ∩ K) ((A ∩ H) ∩ K) := by
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      exact (mem_sdiff.mp (mem_inter.mp hy).1).2 ((mem_inter.mp (mem_inter.mp hy').1).2)
    have hcardAK : (A ∩ K).card = ((A \ H) ∩ K).card + ((A ∩ H) ∩ K).card := by
      rw [hsplitAK, card_union_of_disjoint hdisjAK]
    have hsub : (A \ H) ∩ K ⊆ (K \ H).filter (Bare G v) := by
      intro y hy
      obtain ⟨hyAL, hyK⟩ := mem_inter.mp hy
      obtain ⟨hyA, hyH⟩ := mem_sdiff.mp hyAL
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyK, hyH⟩, (mem_filter.mp hyA).2⟩
    change 5 ≤ ((K \ H).filter (Bare G v)).card
    have hle := card_le_card hsub
    omega
  exact ⟨K, hK, hK10, hvK, hWidthEq, hHighKeep, hLowKeep⟩

#print axioms thirteen_ten_six_spoke_successor

end

end Erdos151.Order67.ElevenHighThirteen
