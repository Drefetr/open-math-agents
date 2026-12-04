import Order67HighRowProjection

/-! The independent-append obstruction for `(9,7)` and `(10,6)`
centers when the eight-spoke highs are bare isolates and `(10,7)` is absent. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- In the isolated-mark branch, a high's grade is at most eight plus
its spoke deficit. The mark condition encodes that each eight-spoke high
has no bare high neighbor. -/
theorem isolated_mark_grade_le_spoke_deficit {H : Finset (Fin n)}
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hMarks : ∀ z ∈ H, bareContacts G (univ \ H) z = 8 → bareDegree G z = 8)
    (hNoT : ∀ z ∈ H, bareDegree G z = 10 → bareContacts G (univ \ H) z ≤ 6) :
    ∀ z ∈ H, bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z) := by
  intro z hz
  have hGrade := hHigh z hz
  have hSpoke := hSpokes z hz
  by_cases hEight : bareContacts G (univ \ H) z = 8
  · simp [hEight, hMarks z hz hEight]
  · by_cases hTen : bareDegree G z = 10
    · have := hNoT z hz hTen
      omega
    · omega

/-- Neither a bare nine of high width at most two nor a bare ten of
high width at most four admits an independent append under the
isolated-mark grade bound and the local packing floors. -/
theorem isolated_spoke_center_no_append {I H : Finset (Fin n)} {x y : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hy : y ∉ I)
    (hSize : (I.card = 9 ∧ (I ∩ H).card ≤ 2) ∨ (I.card = 10 ∧ (I ∩ H).card ≤ 4))
    (hOld : ∀ z ∈ I, Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10) (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hGradeDeficit : ∀ z ∈ H, bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z))
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let effective := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective)) :
    ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
  classical
  intro hAppend
  have hStep : OrdinaryEnlargementStep G I (insert y I) := by
    have hEmpty : I \ insert y I = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert y I)
    refine ⟨card_insert_of_notMem hy, by simp [hEmpty], ?_⟩
    intro z hz
    simp [hEmpty] at hz
  obtain ⟨K, k, hInd, hLocal, hRest⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
  have hChain : OrdinaryEnlargementChain G I K (k + 1) := .step hStep hRest
  have hKSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  have hKMax := hMax K hInd
  have hKMin : 10 ≤ K.card := by rcases hSize with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  let F := if K.card = 10 then 63 else if K.card = 11 then 74 else 84
  have hF : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h10, h11, h12⟩ := hFloor K hInd hLocal
    have hNum : K.card = 10 ∨ K.card = 11 ∨ K.card = 12 := by omega
    rcases hNum with h | h | h
    · simpa [F, h] using h10 h
    · simpa [F, h] using h11 h
    · simpa [F, h] using h12 h
  have hIReach : k + 1 < I.card := by rcases hSize with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨_, hxOut, _, _, _, hMarked⟩ :=
    terminal_high_row_budgets hx hH hIReach hOld hInd hChain hLow hSpokes hF
  let S := K ∩ H
  let d := ∑ z ∈ S, (8 - bareContacts G (univ \ H) z)
  let p := ((I ∩ H) ∩ K).card
  have hWidth : S.card ≤ (I ∩ H).card + 1 + 2 * k := by
    have hSub : insert y I ∩ H ⊆ insert y (I ∩ H) := by
      intro z hz
      obtain ⟨hzA, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzA with rfl | hzI
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hzI, hzH⟩)
    have hAppendWidth := (card_le_card hSub).trans (card_insert_le y (I ∩ H))
    have h := enlargement_chain_high_count (H := H) hRest.toEnlargementChain
    change S.card + _ ≤ _ at h
    omega
  have hP : p ≤ (I ∩ H).card := card_le_card inter_subset_left
  have hLowCard : S.card + (K \ H).card = K.card := card_inter_add_card_sdiff K H
  have hLost : (I \ K).card ≤ k := by
    have hAll := (enlargement_chain_bounds hRest.toEnlargementChain).2.1
    exact (card_le_card (sdiff_subset_sdiff_left K (subset_insert y I))).trans hAll
  have hMeet : (I ∩ K).card ≤ bareContacts G K x := by
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_inter.mp hz).2, hOld z (mem_inter.mp hz).1⟩
  have hRetained := card_sdiff_add_card_inter I K
  have hStrong := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hF
  have hRaw : F + (I.card - k - 2) ≤ ∑ z ∈ K, bareDegree G z := by omega
  have hLowCap : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
        (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _ ∈ K \ H, 5)
  have hBareSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hBareSplit
  change (∑ z ∈ K \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hBareSplit
  have hRawGrade : F + (I.card - k - 2) ≤ 5 * (K \ H).card + ∑ z ∈ S, bareDegree G z := by
    omega
  have hGrade : (∑ z ∈ S, bareDegree G z) ≤ 10 * S.card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (fun z hz => hHigh z (mem_inter.mp hz).2) :
        (∑ z ∈ S, bareDegree G z) ≤ ∑ _ ∈ S, 10)
  have hDeficit : (∑ z ∈ S, bareDegree G z) ≤ 8 * S.card + d := by
    calc
      _ ≤ ∑ z ∈ S, (8 + (8 - bareContacts G (univ \ H) z)) :=
        sum_le_sum fun z hz => hGradeDeficit z (mem_inter.mp hz).2
      _ = _ := by simp [sum_add_distrib, d, Nat.mul_comm]
  change F + (I.card - (k + 1) - p) + d + _ ≤ 5 * K.card + 28 + S.card at hMarked
  have hMarked' := (Nat.le_add_right _ _).trans hMarked
  rcases hSize with ⟨hOldSize, hOldWidth⟩ | ⟨hOldSize, hOldWidth⟩
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · have hK10 : K.card = 10 := by omega
      simp [F, hK10] at hRawGrade hMarked'
      omega
    · have hK11 : K.card = 11 := by omega
      simp [F, hK11] at hRawGrade hMarked'
      omega
    · have hK12 : K.card = 12 := by omega
      simp [F, hK12] at hRawGrade hMarked'
      omega
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · have hK11 : K.card = 11 := by omega
      simp [F, hK11] at hRawGrade hMarked'
      omega
    · have hK12 : K.card = 12 := by omega
      simp [F, hK12] at hRawGrade hMarked'
      omega

/-- The append obstruction forces every ordinary neighbor of either
center to be a bare neighbor. -/
theorem isolated_spoke_center_pure {I H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hSize : (I.card = 9 ∧ (I ∩ H).card ≤ 2) ∨ (I.card = 10 ∧ (I ∩ H).card ≤ 4))
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10) (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hGradeDeficit : ∀ z ∈ H, bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z))
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let effective := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective)) :
    ∀ y, G.Adj x y → Bare G x y := by
  intro y hy
  by_contra hNotBare
  have hyOut : y ∉ I := fun h => hNotBare ((hOld y).mp h)
  apply isolated_spoke_center_no_append hH hx hyOut hSize (fun z hz => (hOld z).mp hz)
    hHigh hLow hSpokes hGradeDeficit hMax hFloor
  intro a ha b hb hne hab
  change a ∈ insert y I at ha
  change b ∈ insert y I at hb
  rcases mem_insert.mp ha with hEq | haOld
  · subst a
    rcases mem_insert.mp hb with hEq | hbOld
    · exact hne hEq.symm
    · exact ((hOld b).mp hbOld).2 ⟨y, hy.symm, hab⟩
  · rcases mem_insert.mp hb with hEq | hbOld
    · subst b
      exact ((hOld a).mp haOld).2 ⟨y, hy.symm, hab.symm⟩
    · exact ((hOld a).mp haOld).2 ⟨b, ((hOld b).mp hbOld).1.symm, hab.symm⟩

end Erdos151.Order67
