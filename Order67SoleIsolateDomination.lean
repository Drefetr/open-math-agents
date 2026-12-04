import Order67SoleIsolateNoTenSeven

/-! Ordinary domination by the bare eight-neighborhood of the sole
isolated mark. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

noncomputable def bareNeighborhood (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (Bare G v)

/-- Every vertex outside the bare eight of the sole isolated mark has an
ordinary edge to a member of that eight. -/
theorem sole_isolate_bare_eight_dominates
    {H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hEight : bareDegree G x = 8)
    (hIso : bareContacts G H x = 0)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hUnique : ∀ v ∈ H, v ≠ x → bareContacts G (univ \ H) v ≤ 7)
    (hNoT : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 6)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hLowMax : ∀ S : Finset (Fin n), S ⊆ univ \ H → G.IsIndepSet S → S.card ≤ 8)
    (hFloors : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let pack := ∑ v ∈ univ \ S, min (bareContacts G S v) 2
      (S.card = 9 → 52 ≤ pack) ∧ (S.card = 10 → 63 ≤ pack) ∧
      (S.card = 11 → 74 ≤ pack) ∧ (S.card = 12 → 84 ≤ pack)) :
    ∀ y ∉ bareNeighborhood G x,
      ∃ z ∈ bareNeighborhood G x, G.Adj y z := by
  classical
  let N := bareNeighborhood G
  have hOld (v z : Fin n) : z ∈ N v ↔ Bare G v z := by simp [N, bareNeighborhood]
  have hNCard (v : Fin n) : (N v).card = bareDegree G v := by simp [N, bareNeighborhood, bareDegree]
  have hNWidth (v : Fin n) : (N v ∩ H).card = bareContacts G H v := by
    apply congrArg Finset.card
    ext z
    simp [N, bareNeighborhood, and_comm]
  have hNSpokes (v : Fin n) : (N v \ H).card = bareContacts G (univ \ H) v := by
    apply congrArg Finset.card
    ext z
    simp [N, bareNeighborhood, and_comm]
  have hOldHigh : N x ∩ H = ∅ := by
    apply card_eq_zero.mp
    rw [hNWidth, hIso]
  have hOldLow : N x ⊆ univ \ H := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _, fun hzH => by
      have : z ∈ N x ∩ H := mem_inter.mpr ⟨hz, hzH⟩
      rw [hOldHigh] at this
      simp at this⟩
  have hDeficit : ∀ v ∈ H,
      bareDegree G v ≤ 8 + (8 - bareContacts G (univ \ H) v) := by
    have hMarkGrade (v : Fin n) (hv : v ∈ H)
        (hc : bareContacts G (univ \ H) v = 8) : bareDegree G v = 8 := by
      by_cases hvx : v = x
      · simpa [hvx] using hEight
      · have := hUnique v hv hvx
        omega
    exact isolated_mark_grade_le_spoke_deficit hHigh hSpokes hMarkGrade hNoT
  have hPure := sole_isolate_pure_without_ten_seven
    hH hx hEight hIso hLow hHigh hSpokes hUnique hNoT hMax hLowMax hFloors
  intro y hyOld
  by_contra hNoEdge
  have hMiss : ∀ z ∈ N x, ¬ G.Adj y z := by
    intro z hz hadj
    exact hNoEdge ⟨z, hz, hadj⟩
  have hAppend : G.IsIndepSet (insert y (N x) : Finset (Fin n)) := by
    intro u hu v hv hne huv
    change u ∈ insert y (N x) at hu
    change v ∈ insert y (N x) at hv
    rcases mem_insert.mp hu with rfl | huOld
    · rcases mem_insert.mp hv with rfl | hvOld
      · exact hne rfl
      · exact hMiss v hvOld huv
    · rcases mem_insert.mp hv with rfl | hvOld
      · exact hMiss u huOld huv.symm
      · have hBare := (hOld x u).mp huOld
        have hVx := (hOld x v).mp hvOld
        exact hBare.2 ⟨v, hVx.1.symm, huv.symm⟩
  by_cases hyH : y ∈ H
  · have hType := sole_isolate_high_append_type hH hx hyH hEight hOldHigh
      (fun z hz => (hOld x z).mp hz) hAppend hIso hLow hHigh hSpokes hUnique hNoT hMax hFloors
    have hNParts := card_sdiff_add_card_inter (N y) H
    rw [hNSpokes y, hNCard y] at hNParts
    have hShape :
        ((N y).card = 9 ∧ (N y ∩ H).card ≤ 2) ∨
        ((N y).card = 10 ∧ (N y ∩ H).card ≤ 4) := by
      change (bareDegree G y = 9 ∧ _) ∨ (bareDegree G y = 10 ∧ _)
      rcases hType with ⟨hGrade, hSpoke⟩ | ⟨hGrade, hSpoke⟩
      · left
        refine ⟨?_, ?_⟩
        · exact hGrade
        · have hWidth := hNParts
          rw [hSpoke] at hWidth
          omega
      · right
        refine ⟨?_, ?_⟩
        · exact hGrade
        · have hWidth := hNParts
          rw [hSpoke] at hWidth
          omega
    have hyOldCard : (N y).card = bareDegree G y := hNCard y
    have hxNotNy : x ∉ N y := by
      intro hxNy
      have hBareYX := (hOld y x).mp hxNy
      have hBareXY : Bare G x y := by
        refine ⟨hBareYX.1.symm, ?_⟩
        rintro ⟨w, hwx, hwy⟩
        exact hBareYX.2 ⟨w, hwy, hwx⟩
      have hPos : 0 < bareContacts G H x := by
        have hm : y ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hyH, hBareXY⟩
        change 0 < (H.filter (Bare G x)).card
        exact card_pos.mpr ⟨y, hm⟩
      omega
    have hXMissesYOld : ∀ z ∈ N y, ¬ G.Adj x z := by
      intro z hz hAdj
      have hzX : z ∈ N x := (hOld x z).mpr (hPure z hAdj)
      exact hMiss z hzX ((hOld y z).mp hz).1
    have hAppendBack : G.IsIndepSet (insert x (N y) : Finset (Fin n)) := by
      intro u hu v hv hne huv
      change u ∈ insert x (N y) at hu
      change v ∈ insert x (N y) at hv
      rcases mem_insert.mp hu with rfl | huOld
      · rcases mem_insert.mp hv with rfl | hvOld
        · exact hne rfl
        · exact hXMissesYOld v hvOld huv
      · rcases mem_insert.mp hv with rfl | hvOld
        · exact hXMissesYOld u huOld huv.symm
        · have hBare := (hOld y u).mp huOld
          have hVBare := (hOld y v).mp hvOld
          exact hBare.2 ⟨v, hVBare.1.symm, huv.symm⟩
    have hNoAppend := isolated_spoke_center_no_append hH hyH hxNotNy hShape
      (fun z hz => (hOld y z).mp hz) hHigh hLow hSpokes hDeficit hMax
      (fun S hInd hS => ⟨(hFloors S hInd hS).2.1, (hFloors S hInd hS).2.2.1, (hFloors S hInd hS).2.2.2⟩)
    exact hNoAppend hAppendBack
  · have hSubset : insert y (N x) ⊆ univ \ H := by
      intro z hz
      apply mem_sdiff.mpr
      refine ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hz with rfl | hzOld
      · exact hyH
      · intro hzH
        have h := mem_inter.mpr ⟨hzOld, hzH⟩
        rw [hOldHigh] at h
        simp at h
    have hBound := hLowMax _ hSubset hAppend
    rw [card_insert_of_notMem hyOld, hNCard x, hEight] at hBound
    omega

/-- A low-good high shares a bare low with an isolated mark whose bare
neighborhood dominates ordinarily. -/
theorem sole_isolate_common_bare_low {H : Finset (Fin n)} {x y : Fin n}
    (hIso : bareContacts G H x = 0) (hy : y ∈ H)
    (hDom : ∀ v ∉ bareNeighborhood G x, ∃ z ∈ bareNeighborhood G x, G.Adj v z)
    (hGood : ∀ z ∉ H, G.Adj y z → Bare G y z) :
    ∃ z ∉ H, Bare G x z ∧ Bare G y z := by
  classical
  have hEmpty : H.filter (Bare G x) = ∅ := card_eq_zero.mp hIso
  have hLow (z : Fin n) (hz : z ∈ bareNeighborhood G x) : z ∉ H := by
    intro hzH
    have hzBare : Bare G x z := (mem_filter.mp hz).2
    have h := mem_filter.mpr ⟨hzH, hzBare⟩
    rw [hEmpty] at h
    simp at h
  obtain ⟨z, hz, hyz⟩ := hDom y (fun hyN => hLow y hyN hy)
  exact ⟨z, hLow z hz, (mem_filter.mp hz).2, hGood z (hLow z hz) hyz⟩

end Erdos151.Order67
