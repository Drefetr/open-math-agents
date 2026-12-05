import Order67ElevenHighThirteenAfterNine
import Order67TenHighTwelveSpokes

/-! Isolation of eight-spoke highs when there are at least seven of them. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.twelve_eight_spoke_neighbor_profile (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade8 : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v ≤ 9)
    (hMany : 7 ≤ (H.filter fun v => spokes G H v = 8).card)
    {u w : Fin 67} (hu : u ∈ H) (hw : w ∈ H)
    (hu8 : spokes G H u = 8) (huw : G.Adj u w) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 12 ∧
      (I ∩ H).card = 7 ∧ (∀ x ∈ I ∩ H, spokes G H x = 8) ∧ w ∈ I ∧
      (H.filter fun x => spokes G H x = 8).card = 8 := by
  let C := (lows H).filter (Bare G u)
  let B := insert w C
  have hC : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hwNotC : w ∉ C := fun hwC => (mem_sdiff.mp (hCL hwC)).2 hw
  have hMiss : ∀ x ∈ C, ¬ G.Adj w x := by
    intro x hx hwx
    exact (hOld x hx).2 ⟨w, huw.symm, hwx⟩
  have hCInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hBInd : G.IsIndepSet B := by
    dsimp [B]
    exact indep_insert_of_misses hCInd hMiss
  have hBSize : B.card = 9 := by simp [B, hwNotC, hC]
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hBInd
  have hBounds := enlargement_chain_bounds hChain
  have hSize : I.card = 9 + m := by omega
  have hMax : I.card ≤ 12 := by
    have := hI.card_le_indepNum
    rw [hAlpha] at this
    omega
  have hm : m ≤ 3 := by omega
  have hCInB : C ⊆ B := by simp [B]
  have hRetain : 8 - m ≤ (C ∩ I).card := by
    have hLost : (C \ I).card ≤ m :=
      (card_le_card (show C \ I ⊆ B \ I from fun x hx =>
        mem_sdiff.mpr ⟨hCInB (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)).trans hBounds.2.1
    have hCut := card_sdiff_add_card_inter C I
    omega
  have hContact : 8 - m ≤ bareContacts G (I \ H) u := by
    have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
        (mem_sdiff.mp (hCL (mem_inter.mp hx).1)).2⟩, hOld x (mem_inter.mp hx).1⟩
    exact hRetain.trans (card_le_card hSub)
  have huNotI : u ∉ I := by
    intro huI
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
    have hux := (hOld x (mem_inter.mp hx).1).1
    exact hI huI (mem_inter.mp hx).2 hux.ne hux
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huNotI⟩
  let S := I ∩ H
  let L := I \ H
  let A := H.filter fun x => spokes G H x = 8
  let K := S.filter fun x => spokes G H x = 8
  let D := S \ K
  let U := (H \ I).erase u
  let U8 := U.filter fun x => spokes G H x = 8
  have hAmin : 7 ≤ A.card := by simpa [A] using hMany
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  have hLowPart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
  have hBHigh : (B ∩ H) = {w} := by
    ext x
    constructor
    · intro hx
      rcases mem_inter.mp hx with ⟨hxB, hxH⟩
      rcases mem_insert.mp hxB with hxw | hxC
      · simp [hxw]
      · exact False.elim ((mem_sdiff.mp (hCL hxC)).2 hxH)
    · intro hx
      have hxw : x = w := by simpa using hx
      subst x
      exact mem_inter.mpr ⟨mem_insert_self _ _, hw⟩
  have hNewHigh : S.card ≤ 1 + 2 * m := by
    have hSub : S ⊆ (B ∩ H) ∪ (I \ B) := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact mem_union_left _ (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).1, hxB⟩)
    have hCard := (card_le_card hSub).trans (card_union_le _ _)
    have hAdded := hBounds.2.2
    rw [hBHigh] at hCard
    simp only [card_singleton] at hCard
    omega
  have hKS : K ⊆ S := filter_subset _ _
  have hKD : K.card + D.card = S.card := by
    have hCut := card_sdiff_add_card_inter S K
    have hEq : S ∩ K = K := by
      ext x
      simp only [mem_inter]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨(mem_filter.mp hx).1, hx⟩⟩
    rw [hEq] at hCut
    dsimp [D]
    omega
  have hKsum : (∑ x ∈ K, spokes G H x) = 8 * K.card := by
    calc
      (∑ x ∈ K, spokes G H x) = ∑ _x ∈ K, (8 : Nat) := by
        apply sum_congr rfl
        intro x hx
        exact (mem_filter.mp hx).2
      _ = _ := by simp [Nat.mul_comm]
  have hDsum : (∑ x ∈ D, spokes G H x) ≤ 7 * D.card := by
    have hEach (x : Fin 67) (hx : x ∈ D) : spokes G H x ≤ 7 := by
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      have hxNot : spokes G H x ≠ 8 := by
        intro he
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxS, he⟩)
      have hxCap := hSpokes x hxH
      omega
    calc
      (∑ x ∈ D, spokes G H x) ≤ ∑ _x ∈ D, (7 : Nat) := sum_le_sum hEach
      _ = _ := by simp [Nat.mul_comm]
  have hSpokeSum : (∑ x ∈ S, spokes G H x) ≤ 7 * S.card + K.card := by
    have hSplit := sum_sdiff (f := fun x => spokes G H x) hKS
    rw [show S \ K = D by rfl, hKsum] at hSplit
    omega
  have hKSubA : K ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,
      (mem_filter.mp hx).2⟩
  have hASub : A ⊆ K ∪ insert u U8 := by
    intro x hxA
    by_cases hxK : x ∈ K
    · exact mem_union_left _ hxK
    · have hxH := (mem_filter.mp hxA).1
      by_cases hxI : x ∈ I
      · have hxS : x ∈ S := mem_inter.mpr ⟨hxI, hxH⟩
        have hxSp := (mem_filter.mp hxA).2
        exact False.elim (hxK (mem_filter.mpr ⟨hxS, hxSp⟩))
      · by_cases hxu : x = u
        · exact mem_union_right _ (mem_insert.mpr (Or.inl hxu))
        · have hxU : x ∈ U := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxI⟩⟩
          exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hxU, (mem_filter.mp hxA).2⟩)))
  have hAcount : A.card ≤ K.card + U8.card + 1 := by
    calc
      A.card ≤ (K ∪ insert u U8).card := card_le_card hASub
      _ ≤ K.card + (insert u U8).card := card_union_le _ _
      _ ≤ K.card + (U8.card + 1) := by
        have := card_insert_le u U8
        omega
      _ = K.card + U8.card + 1 := by omega
  have hOmittedC8Short : U8.card ≤ ∑ x ∈ U, (2 - bareContacts G S x) := by
    have hU8Sum : U8.card = ∑ x ∈ U8, (1 : Nat) := by simp
    rw [hU8Sum]
    calc
      (∑ x ∈ U8, (1 : Nat)) ≤ ∑ x ∈ U8, (2 - bareContacts G S x) := by
        apply sum_le_sum
        intro x hx
        have hxU := (mem_filter.mp hx).1
        have hxA := (mem_filter.mp hx).2
        have hxH := (mem_sdiff.mp (mem_erase.mp hxU).2).1
        have hGrade := hGrade8 x hxH hxA
        have hSplit := bare_grade_spoke_split (G := G) (H := H) x
        have hCut : bareContacts G S x ≤ bareContacts G H x :=
          card_le_card (filter_subset_filter _ inter_subset_right)
        omega
      _ ≤ ∑ x ∈ U, (2 - bareContacts G S x) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hMark := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G L u +
      (∑ x ∈ U, (2 - bareContacts G S x)) ≤
    5 * L.card + (∑ x ∈ S, spokes G H x) + 2 * (H \ I).card at hMark
  have hMarkedBound : effective G I + bareContacts G L u + A.card ≤
      68 + 5 * m + 2 * K.card := by
    have hMark' : effective G I + bareContacts G L u + U8.card ≤
        67 + 5 * m + K.card := by
      have hLowCount : L.card + S.card = 9 + m := hLowPart.trans hSize
      have hHighCount : (H \ I).card + S.card = 11 := hHighPart
      have hSpokeSum' : (∑ x ∈ S, spokes G H x) ≤ 7 * S.card + K.card := hSpokeSum
      omega
    omega
  have hKleT : K.card ≤ S.card := card_le_card hKS
  have hQ : 8 - m ≤ bareContacts G L u := hContact
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  rw [hSize] at hFloor
  have hKGrade : (∑ x ∈ K, bareDegree G x) ≤ 9 * K.card := by
    calc
      (∑ x ∈ K, bareDegree G x) ≤ ∑ _x ∈ K, (9 : Nat) :=
        sum_le_sum fun x hx => hGrade8 x (mem_inter.mp (mem_filter.mp hx).1).2
          (mem_filter.mp hx).2
      _ = 9 * K.card := by simp [Nat.mul_comm]
  have hDGrade : (∑ x ∈ D, bareDegree G x) ≤ 12 * D.card := by
    calc
      (∑ x ∈ D, bareDegree G x) ≤ ∑ _x ∈ D, (12 : Nat) := by
        apply sum_le_sum
        intro x hx
        have hxS := (mem_sdiff.mp hx).1
        have hxH := (mem_inter.mp hxS).2
        have := bare_degree_le_independence_number G x
        rw [hAlpha] at this
        exact this
      _ = 12 * D.card := by simp [Nat.mul_comm]
  have hSDGrade := sum_sdiff (f := fun x => bareDegree G x) hKS
  rw [show S \ K = D by rfl] at hSDGrade
  have hSGrade : (∑ x ∈ S, bareDegree G x) + 3 * K.card ≤ 12 * S.card := by
    omega
  have hISplit := sum_sdiff (f := fun x => bareDegree G x)
    (show S ⊆ I from inter_subset_left)
  have hISDiff : I \ S = L := by
    ext x
    simp [S, L, and_comm]
  rw [hISDiff] at hISplit
  have hLowGrade : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := L)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2))
  have hRawCap : (∑ x ∈ I, bareDegree G x) + 3 * K.card ≤
      5 * L.card + 12 * S.card := by omega
  have hRawEq := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRawEq
  have hCharge := single_le_sum (s := univ \ I)
    (f := fun x => bareContacts G I x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ u, huNotI⟩)
  have hContactParts := bareContacts_partition (I := I) (H := H) (G := G) u
  have hRawNumerical : effective G I + 3 * K.card ≤ 46 + 20 * m := by
    have hSizeCount : L.card + S.card = 9 + m := hLowPart.trans hSize
    have hTbound : S.card ≤ 1 + 2 * m := hNewHigh
    have hCenterContact : 8 - m ≤ bareContacts G I u := by omega
    have hCenterExcess : effective G I + (bareContacts G I u - 2) ≤
        (∑ x ∈ I, bareDegree G x) := by omega
    omega
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with hm0 | hm1 | hm2 | hm3
  · simp [rankFloor, hm0] at hFloor
    omega
  · simp [rankFloor, hm1] at hFloor
    by_cases hk : K.card ≤ 1
    · have hMarkedSmall := hMarkedBound
      rw [hm1] at hMarkedSmall
      have hAmin' : 7 ≤ A.card := hAmin
      omega
    · have hRaw := bareDegree_sum_eq_effective_add_excess hI
      have hSmallK : 2 ≤ K.card := by omega
      omega
  · simp [rankFloor, hm2] at hFloor
    by_cases hk : K.card ≤ 4
    · have hMarkedSmall := hMarkedBound
      rw [hm2] at hMarkedSmall
      have hAmin' : 7 ≤ A.card := hAmin
      omega
    · have hRaw := bareDegree_sum_eq_effective_add_excess hI
      have hLargeK : 5 ≤ K.card := by omega
      omega
  · simp [rankFloor, hm3] at hFloor
    have huA : u ∈ A := mem_filter.mpr ⟨hu, hu8⟩
    have huNotK : u ∉ K := by
      intro huK
      exact huNotI (mem_inter.mp (mem_filter.mp huK).1).1
    have hKA : K ⊆ A := hKSubA
    have hInsertSub : insert u K ⊆ A := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxK
      · exact huA
      · exact hKA hxK
    have hA : K.card + 1 ≤ A.card := by
      have hCard := card_le_card hInsertSub
      rw [card_insert_of_notMem huNotK] at hCard
      omega
    have hKsmall : K.card ≤ S.card := hKleT
    have hSmax : S.card ≤ 7 := by rw [hm3] at hNewHigh; omega
    have hKfromFloor : 7 ≤ K.card := by
      have h := hMarkedBound
      rw [hm3] at h
      omega
    have hK : K.card = 7 := by omega
    have hAeq : A.card = 8 := by omega
    have hScard : S.card = 7 := by omega
    have hDcard : D.card = 0 := by omega
    have hAll : ∀ x ∈ S, spokes G H x = 8 := by
      intro x hx
      have hxK : x ∈ K := by
        by_contra hxK
        have hxD : x ∈ D := mem_sdiff.mpr ⟨hx, hxK⟩
        have := card_pos.mpr ⟨x, hxD⟩
        omega
      exact (mem_filter.mp hxK).2
    have hwI : w ∈ I := by
      by_contra hwI
      have hSub : S ⊆ I \ B := by
        intro x hx
        have hxI := (mem_inter.mp hx).1
        have hxH := (mem_inter.mp hx).2
        have hxB : x ∉ B := by
          intro hxB
          have hxEq : x = w := by
            rcases mem_insert.mp hxB with rfl | hxC
            · rfl
            · exact False.elim ((mem_sdiff.mp (hCL hxC)).2 hxH)
          subst x
          exact hwI hxI
        exact mem_sdiff.mpr ⟨hxI, hxB⟩
      have hNew := (card_le_card hSub).trans hBounds.2.2
      rw [hScard, hm3] at hNew
      omega
    exact ⟨I, hI, by rw [hSize, hm3], hScard, hAll, hwI, hAeq⟩

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_eight_spoke_neighbor_profile
