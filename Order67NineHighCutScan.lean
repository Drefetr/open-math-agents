import Order67NineHighCutPacked

/-! Enumerate only independent supports that omit the prescribed vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def nineHighScan (row : Fin 9 → Nat) (blocked : List (Fin 9)) (test : Nat → Bool) :
    List (Fin 9) → Nat → Bool
  | [], m => if 4 ≤ nineHighPopcount m then test m else true
  | v :: rest, m =>
    if v ∈ blocked ∨ (row v &&& m) % 512 ≠ 0 then
      nineHighScan row blocked test rest m
    else
      nineHighScan row blocked test rest m && nineHighScan row blocked test rest (m ||| 2 ^ v.val)

private theorem nine_high_insert_mask (v : Fin 9) (m : Nat) :
    atlasMaskOfNat 9 (m ||| 2 ^ v.val) = insert v (atlasMaskOfNat 9 m) := by
  ext x
  have hEq : v.val = x.val ↔ x = v :=
    ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
  simp only [atlasMaskOfNat, mem_filter, mem_univ, true_and, Nat.testBit_lor,
    Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, mem_insert, hEq, or_comm]

private theorem nine_high_scan_complete_aux {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    {blocked : List (Fin 9)} {test : Nat → Bool} {T : Finset (Fin 9)}
    (hInd : B.IsIndepSet T) (hWidth : 4 ≤ T.card) (hDisjoint : Disjoint T blocked.toFinset)
    (choices : List (Fin 9)) (m : NineHighMask)
    (hSub : atlasMaskOfNat 9 m.val ⊆ T) (hCover : T ⊆ atlasMaskOfNat 9 m.val ∪ choices.toFinset)
    (hCheck : nineHighScan row blocked test choices m.val = true) :
    ∃ n : NineHighMask, atlasMaskOfNat 9 n.val = T ∧ test n.val = true := by
  induction choices generalizing m with
  | nil =>
    have hRev : T ⊆ atlasMaskOfNat 9 m.val := by simpa using hCover
    have he := subset_antisymm hSub hRev
    have hSize : 4 ≤ nineHighPopcount m.val := by rwa [nine_high_popcount_card, he]
    exact ⟨m, he, by simpa [nineHighScan, hSize] using hCheck⟩
  | cons v rest ih =>
    by_cases hv : v ∈ T
    · have hvFree : v ∉ blocked := fun h =>
        Finset.disjoint_left.mp hDisjoint hv (List.mem_toFinset.mpr h)
      have hEmpty : ((atlasMaskOfNat 9 m.val).filter (B.Adj v)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxS, hvx⟩ := mem_filter.mp hx
        exact hInd hv (hSub hxS) hvx.ne hvx
      have hZero : (row v &&& m.val) % 512 = 0 :=
        (nine_high_popcount_zero_iff _).mp (by rw [nine_high_packed_contacts hAdj, hEmpty, card_empty])
      let mNext : NineHighMask :=
        ⟨m.val ||| 2 ^ v.val, Nat.or_lt_two_pow m.isLt (Nat.pow_lt_pow_right (by decide) v.isLt)⟩
      have hInsert : atlasMaskOfNat 9 mNext.val = insert v (atlasMaskOfNat 9 m.val) :=
        nine_high_insert_mask v m.val
      have hNextSub : atlasMaskOfNat 9 mNext.val ⊆ T := by
        rw [hInsert]
        exact insert_subset hv hSub
      have hNextCover : T ⊆ atlasMaskOfNat 9 mNext.val ∪ rest.toFinset := by
        rw [hInsert]
        intro x hx
        rcases mem_union.mp (hCover hx) with hOld | hChoices
        · exact mem_union_left _ (mem_insert_of_mem hOld)
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hChoices) with rfl | hRest
          · exact mem_union_left _ (mem_insert_self _ _)
          · exact mem_union_right _ (List.mem_toFinset.mpr hRest)
      have hNextCheck : nineHighScan row blocked test rest mNext.val = true := by
        have hNot : ¬ (v ∈ blocked ∨ (row v &&& m.val) % 512 ≠ 0) := by simp [hvFree, hZero]
        simp only [nineHighScan, if_neg hNot, Bool.and_eq_true] at hCheck
        exact hCheck.2
      exact ih mNext hNextSub hNextCover hNextCheck
    · have hRestCover : T ⊆ atlasMaskOfNat 9 m.val ∪ rest.toFinset := by
        intro x hx
        rcases mem_union.mp (hCover hx) with hOld | hChoices
        · exact mem_union_left _ hOld
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hChoices) with rfl | hRest
          · exact (hv hx).elim
          · exact mem_union_right _ (List.mem_toFinset.mpr hRest)
      have hSkip : nineHighScan row blocked test rest m.val = true := by
        by_cases hBlocked : v ∈ blocked ∨ (row v &&& m.val) % 512 ≠ 0
        · simpa only [nineHighScan, hBlocked, if_true] using hCheck
        · simp only [nineHighScan, hBlocked, if_false, Bool.and_eq_true] at hCheck
          exact hCheck.1
      exact ih m hSub hRestCover hSkip

theorem nine_high_scan_complete {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    {blocked : List (Fin 9)} {test : Nat → Bool} {S : Finset (Fin 9)}
    (hInd : B.IsIndepSet S) (hWidth : 4 ≤ S.card) (hDisjoint : Disjoint S blocked.toFinset)
    (hCheck : nineHighScan row blocked test (List.finRange 9) 0 = true) :
    ∃ m : NineHighMask, atlasMaskOfNat 9 m.val = S ∧ test m.val = true := by
  apply nine_high_scan_complete_aux hAdj hInd hWidth hDisjoint (List.finRange 9) ⟨0, by decide⟩
  · simp [atlasMaskOfNat]
  · intro v _
    exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_finRange v))
  · exact hCheck

end Erdos151.Order67
