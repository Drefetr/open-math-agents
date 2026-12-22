import Order67IsolatedMarkAppendRanks

/-! An isolated eight-spoke high is pure when it is the sole mark
and there is no bare `(10,7)` high. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- With a sole isolated mark and no `(10,7)` high, a high that can
append to the mark's bare eight survives and has type `(9,7)` or `(10,6)`. -/
theorem sole_isolate_high_append_type
    {I H : Finset (Fin n)} {x y : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hy : y ∈ H)
    (hI : I.card = 8) (hIHigh : I ∩ H = ∅)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hAppend : G.IsIndepSet (insert y I : Finset (Fin n)))
    (hIso : bareContacts G H x = 0)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hUnique : ∀ v ∈ H, v ≠ x → bareContacts G (univ \ H) v ≤ 7)
    (hNoT : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 6)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloors : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let pack := ∑ v ∈ univ \ S, min (bareContacts G S v) 2
      (S.card = 9 → 52 ≤ pack) ∧ (S.card = 10 → 63 ≤ pack) ∧
      (S.card = 11 → 74 ≤ pack) ∧ (S.card = 12 → 84 ≤ pack)) :
    (bareDegree G y = 9 ∧ bareContacts G (univ \ H) y = 7) ∨
      (bareDegree G y = 10 ∧ bareContacts G (univ \ H) y = 6) := by
  classical
  have hILow (v : Fin n) (hv : v ∈ I) : v ∉ H := by
    intro hvH
    have h := mem_inter.mpr ⟨hv, hvH⟩
    rw [hIHigh] at h
    simp at h
  have hyI : y ∉ I := fun h => hILow y h hy
  obtain ⟨K, k, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
  obtain ⟨hSize, hk, hWidth, hContacts, hRaw, hMarked⟩ :=
    isolated_mark_append_projection hH hx hI hIHigh hOld hy hyI hChain
      hInd hLocal hMax hFloors hLow hSpokes hIso
  let S := K ∩ H
  let deficit (v : Fin n) := 8 - bareContacts G (univ \ H) v
  let d := ∑ v ∈ S, deficit v
  let g := ∑ v ∈ S, bareDegree G v
  have hxK : x ∉ K := by
    intro hxIn
    have hPositive : 0 < bareContacts G (K \ H) x := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hPositive
    obtain ⟨hvLow, hBare⟩ := mem_filter.mp hv
    exact hInd hxIn (mem_sdiff.mp hvLow).1 hBare.1.ne hBare.1
  have hc (v : Fin n) (hv : v ∈ S) : bareContacts G (univ \ H) v ≤ 7 :=
    hUnique v (mem_inter.mp hv).2 (fun he => hxK (he ▸ (mem_inter.mp hv).1))
  have hDeficit : S.card ≤ d := by
    calc
      _ = ∑ _v ∈ S, (1 : Nat) := by simp
      _ ≤ _ := sum_le_sum fun v hv => by
        have := hc v hv
        dsimp [deficit]
        omega
  have hGrade : g ≤ 10 * S.card := by
    calc
      _ ≤ ∑ _v ∈ S, (10 : Nat) := sum_le_sum fun v hv => hHigh v (mem_inter.mp hv).2
      _ = _ := by simp [Nat.mul_comm]
  have hPoint (v : Fin n) (hv : v ∈ S) : bareDegree G v ≤ 8 + deficit v := by
    have hBound := hHigh v (mem_inter.mp hv).2
    have hC := hc v hv
    dsimp [deficit]
    by_cases hTen : bareDegree G v = 10
    · have := hNoT v (mem_inter.mp hv).2 hTen
      omega
    · omega
  have hWeighted : g ≤ 8 * S.card + d := by
    calc
      _ ≤ ∑ v ∈ S, (8 + deficit v) := sum_le_sum hPoint
      _ = _ := by simp [sum_add_distrib, d, Nat.mul_comm]
  change S.card ≤ 1 + 2 * k at hWidth
  change (if k = 0 then 52 else if k = 1 then 63 else if k = 2 then 74 else 84) + 5 * S.card ≤
    39 + 6 * k + g at hRaw
  change (if k = 0 then 52 else if k = 1 then 63 else if k = 2 then 74 else 84) +
    (8 - k) + d + _ ≤ 5 * K.card + 28 + S.card at hMarked
  have hCap := (Nat.le_add_right _ _).trans hMarked
  have hRank : k = 2 := by
    have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hCases with h | h | h | h <;> simp [h] at hRaw hCap <;> omega
  have hFive : S.card = 5 := by
    simp [hRank] at hRaw
    omega
  have hEqual : g = 8 * S.card + d := by
    simp [hRank] at hRaw hCap
    omega
  have hY : y ∈ S := by
    apply mem_inter.mpr
    refine ⟨?_, hy⟩
    by_contra hyK
    have hSub : S ⊆ K \ insert y I := by
      intro v hv
      obtain ⟨hvK, hvH⟩ := mem_inter.mp hv
      refine mem_sdiff.mpr ⟨hvK, ?_⟩
      intro hvAppend
      rcases mem_insert.mp hvAppend with rfl | hvOld
      · exact hyK hvK
      · exact hILow v hvOld hvH
    have hCard := (card_le_card hSub).trans (enlargement_chain_bounds hChain.toEnlargementChain).2.2
    omega
  have hExact : bareDegree G y = 8 + deficit y := by
    by_contra hNe
    have hLt := sum_lt_sum hPoint ⟨y, hY, lt_of_le_of_ne (hPoint y hY) hNe⟩
    change g < _ at hLt
    rw [show (∑ v ∈ S, (8 + deficit v)) = 8 * S.card + d by
      simp [sum_add_distrib, d, Nat.mul_comm]] at hLt
    omega
  have hC := hc y hY
  have hB := hHigh y hy
  dsimp [deficit] at hExact
  omega

/-- Under the remaining no-T hypotheses an isolated sole mark has only
bare ordinary edges. Its low purity uses the independence bound among
the lows, and its high purity uses the centered append rank. -/
theorem sole_isolate_pure_without_ten_seven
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
    ∀ y, G.Adj x y → Bare G x y := by
  classical
  let N (z : Fin n) := univ.filter (Bare G z)
  have hOld (z v : Fin n) : v ∈ N z ↔ Bare G z v := by simp [N]
  have hWidth (z : Fin n) : (N z ∩ H).card = bareContacts G H z := by
    apply congrArg Finset.card
    ext v
    simp [N, and_comm]
  have hSpokeCount (z : Fin n) : (N z \ H).card = bareContacts G (univ \ H) z := by
    apply congrArg Finset.card
    ext v
    simp [N, and_comm]
  have hNoHigh : N x ∩ H = ∅ := card_eq_zero.mp ((hWidth x).trans hIso)
  have hMarkGrade (v : Fin n) (hv : v ∈ H)
      (hC : bareContacts G (univ \ H) v = 8) : bareDegree G v = 8 := by
    by_cases he : v = x
    · simpa [he] using hEight
    · have := hUnique v hv he
      omega
  have hDeficit := isolated_mark_grade_le_spoke_deficit hHigh hSpokes hMarkGrade hNoT
  intro y hy
  by_contra hNotBare
  have hyOld : y ∉ N x := fun h => hNotBare ((hOld x y).mp h)
  have hAppend : G.IsIndepSet (insert y (N x) : Finset (Fin n)) := by
    intro u hu v hv hne huv
    change u ∈ insert y (N x) at hu
    change v ∈ insert y (N x) at hv
    rcases mem_insert.mp hu with he | hu
    · subst u
      rcases mem_insert.mp hv with he | hv
      · exact hne he.symm
      · exact ((hOld x v).mp hv).2 ⟨y, hy.symm, huv⟩
    · rcases mem_insert.mp hv with he | hv
      · subst v
        exact ((hOld x u).mp hu).2 ⟨y, hy.symm, huv.symm⟩
      · exact ((hOld x u).mp hu).2 ⟨v, ((hOld x v).mp hv).1.symm, huv.symm⟩
  by_cases hyH : y ∈ H
  · have hKind := sole_isolate_high_append_type hH hx hyH hEight hNoHigh
      (fun v hv => (hOld x v).mp hv) hAppend hIso hLow hHigh hSpokes hUnique hNoT hMax hFloors
    have hParts := card_inter_add_card_sdiff (N y) H
    rw [hSpokeCount] at hParts
    change (N y ∩ H).card + _ = bareDegree G y at hParts
    have hShape : ((N y).card = 9 ∧ (N y ∩ H).card ≤ 2) ∨
        ((N y).card = 10 ∧ (N y ∩ H).card ≤ 4) := by
      change (bareDegree G y = 9 ∧ _) ∨ (bareDegree G y = 10 ∧ _)
      rcases hKind with ⟨hB, hC⟩ | ⟨hB, hC⟩
      · exact Or.inl ⟨hB, by omega⟩
      · exact Or.inr ⟨hB, by omega⟩
    have hPure := isolated_spoke_center_pure hH hyH hShape (hOld y)
      hHigh hLow hSpokes hDeficit hMax (fun S hInd hS => (hFloors S hInd hS).2)
    have hBack := hPure x hy.symm
    exact hNotBare ⟨hBack.1.symm, fun ⟨z, hxz, hyz⟩ => hBack.2 ⟨z, hyz, hxz⟩⟩
  · have hSub : insert y (N x) ⊆ univ \ H := by
      intro v hv
      apply mem_sdiff.mpr
      refine ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hv with rfl | hOldV
      · exact hyH
      · intro hvH
        have h := mem_inter.mpr ⟨hOldV, hvH⟩
        rw [hNoHigh] at h
        simp at h
    have hBound := hLowMax _ hSub hAppend
    rw [card_insert_of_notMem hyOld, show (N x).card = 8 from hEight] at hBound
    omega

end Erdos151.Order67
