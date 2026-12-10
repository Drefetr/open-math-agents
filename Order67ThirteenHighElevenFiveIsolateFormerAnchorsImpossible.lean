import Order67ThirteenHighElevenFiveIsolateTenSuccessorFormerAnchors

/-! The six-leaf equality successor contradicts the effective and raw floors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow)
open Classical

/-- An isolate-terminal (10,4) anchor cannot have a one-step maximum
successor: its six (8,7) leaves and two selected (8,8) isolates already use
64 units of bare degree, while the effective floor and the center's nine
contacts require total bare degree at least 81. -/
theorem rank_eleven_five_eights_ten_anchor_successor_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (ManyHigh.bareRow G p) J 1) : False := by
  let B := ManyHigh.bareRow G p
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  have hProfile := rank_eleven_five_eights_ten_anchor_successor_exact_profile
    c hH hAlpha hMany hpH hp10 hp4 hJ hJ11 hChain
  rcases hProfile with ⟨hContact, hSelected, hLost, hNew⟩
  have hFormer := rank_eleven_five_eights_ten_anchor_former_highs_exact_eight_seven
    c hH hAlpha hMany hpH hp10 hp4 hJ hJ11 hChain
  have hBcard : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
  change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
  have hOldWidth : (B ∩ H).card = 6 := by omega
  have hpJ : p ∉ J := by
    intro hpJ
    have hPos : 0 < bareContacts G (J \ H) p := by omega
    exact (TwelveHighUpper.omitted_of_positive_low_contacts hJ hPos) hpJ
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp (mem_inter.mp hq).2).1 (mem_filter.mp (mem_inter.mp hq).2).2
      hpH ((mem_filter.mp (mem_inter.mp hq).1).2.1.symm)).elim
  have hSelectedSub : J ∩ U ⊆ J \ B := by
    intro q hq
    have hqNotB : q ∉ B := by
      intro hqB
      have : q ∈ B ∩ U := mem_inter.mpr ⟨hqB, (mem_inter.mp hq).2⟩
      rw [hBU] at this
      exact Finset.notMem_empty q this
    exact mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqNotB⟩
  have hNewOther (q : Fin 67) (hq : q ∈ J \ B) : q ∈ U := by
    by_contra hqU
    have hInsert : insert q (J ∩ U) ⊆ J \ B := by
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | hx
      · exact hq
      · exact hSelectedSub hx
    have hCard := card_le_card hInsert
    have hqnot : q ∉ J ∩ U := fun h => hqU (mem_inter.mp h).2
    rw [card_insert_of_notMem hqnot, hSelected, hNew] at hCard
    omega
  have hOldSub : B ∩ H ⊆ S := by
    intro q hq
    exact mem_inter.mpr ⟨(hFormer q hq).1, (mem_inter.mp hq).2⟩
  have hUsub : J ∩ U ⊆ S := by
    intro q hq
    exact mem_inter.mpr ⟨(mem_inter.mp hq).1, (mem_filter.mp (mem_inter.mp hq).2).1⟩
  have hOldUdisj : Disjoint (B ∩ H) (J ∩ U) := by
    apply Finset.disjoint_left.mpr
    intro q hqOld hqU
    have : q ∈ B ∩ U := mem_inter.mpr ⟨(mem_inter.mp hqOld).1, (mem_inter.mp hqU).2⟩
    rw [hBU] at this
    exact Finset.notMem_empty q this
  have hSlo : 8 ≤ S.card := by
    have hUnionSub : (B ∩ H) ∪ (J ∩ U) ⊆ S := union_subset hOldSub hUsub
    have hCard := card_le_card hUnionSub
    rw [card_union_of_disjoint hOldUdisj, hOldWidth, hSelected] at hCard
    exact hCard
  have hShigh : S ⊆ (B ∩ H) ∪ (J \ B) := by
    intro q hq
    by_cases hqB : q ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hqB, (mem_inter.mp hq).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqB⟩)
  have hSupper : S.card ≤ 8 := by
    calc
      S.card ≤ ((B ∩ H) ∪ (J \ B)).card := card_le_card hShigh
      _ ≤ (B ∩ H).card + (J \ B).card := card_union_le _ _
      _ = 8 := by rw [hOldWidth, hNew]
  have hScard : S.card = 8 := by omega
  have hLowCount : (J \ H).card = 3 := by
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    omega
  have hGrades (q : Fin 67) (hq : q ∈ S) : bareDegree G q = 8 := by
    by_cases hqB : q ∈ B
    · have hqOld : q ∈ B ∩ H := mem_inter.mpr ⟨hqB, (mem_inter.mp hq).2⟩
      exact (hFormer q hqOld).2.2
    · have hqNew : q ∈ J \ B := mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqB⟩
      have hqU := hNewOther q hqNew
      exact rank_eleven_five_eights_grade_eight c hH hAlpha hMany
        (mem_inter.mp hq).2 (mem_filter.mp hqU).2
  have hHighSum : (∑ q ∈ S, bareDegree G q) = 64 := by
    calc
      _ = ∑ _q ∈ S, (8 : Nat) := by
        apply sum_congr rfl
        intro q hq
        exact hGrades q hq
      _ = 64 := by simp [hScard]
  have hLowSum : (∑ q ∈ J \ H, bareDegree G q) ≤ 15 := by
    have hEach : ∀ q ∈ J \ H, bareDegree G q ≤ 5 := by
      intro q hq
      exact c.lowGrade q (mem_sdiff.mp hq).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLowCount] at h
    simpa [mul_comm] using h
  have hRawUpper : (∑ q ∈ J, bareDegree G q) ≤ 79 := by
    have hPart := sum_sdiff (f := fun q => bareDegree G q)
      (show S ⊆ J from inter_subset_left)
    have hDiff : J \ S = J \ H := by
      ext q
      simp [S, and_assoc, and_left_comm, and_comm]
    rw [hDiff] at hPart
    change (∑ q ∈ J \ H, bareDegree G q) + (∑ q ∈ S, bareDegree G q) =
      ∑ q ∈ J, bareDegree G q at hPart
    omega
  have hCenterHigh : 6 ≤ bareContacts G S p := by
    have hSub : B ∩ H ⊆ S.filter (Bare G p) := by
      intro q hq
      exact mem_filter.mpr ⟨hOldSub hq, (mem_filter.mp (mem_inter.mp hq).1).2⟩
    have hCard := card_le_card hSub
    change (B ∩ H).card ≤ bareContacts G S p at hCard
    omega
  have hCenterAll : 9 ≤ bareContacts G J p := by
    have hPartition := bareContacts_partition (G := G) (I := J) (H := H) p
    have hLow : bareContacts G (J \ H) p = 3 := hContact
    have hHigh : bareContacts G (J ∩ H) p = bareContacts G S p := by rfl
    rw [hLow, hHigh] at hPartition
    have hScontacts : bareContacts G S p ≤ bareContacts G J p := by omega
    omega
  have hExcess : 7 ≤ ∑ q ∈ univ \ J, (bareContacts G J q - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun q => bareContacts G J q - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ p, hpJ⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ q ∈ J, bareDegree G q) = effective G J +
    (∑ q ∈ univ \ J, (bareContacts G J q - 2)) at hRaw
  omega

#print axioms rank_eleven_five_eights_ten_anchor_successor_impossible

end Erdos151.Order67
