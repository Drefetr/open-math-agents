import Mathlib.Data.List.OfFn
import Order67RootCoverageGroup250

/-! A small kernel-checked cover of the disjoint side-mask partitions for topology 250. -/
namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph

private def sideMasks : List Nat := [0, 4, 8, 12, 16, 20, 24, 28, 32, 64, 96, 128, 160, 192, 224]

private def maskSequences : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | count + 1, lower, used => sideMasks.flatMap fun mask =>
      if lower ≤ mask ∧ mask &&& used = 0 then
        (maskSequences count mask (used ||| mask)).map (mask :: ·)
      else []

private theorem maskSequences_complete (xs : List Nat) (lower used : Nat)
    (hEach : ∀ m ∈ xs, m ∈ sideMasks ∧ lower ≤ m ∧ m &&& used = 0)
    (hPair : xs.Pairwise fun a b => a ≤ b ∧ b &&& a = 0) :
    xs ∈ maskSequences xs.length lower used := by
  induction xs generalizing lower used with
  | nil => simp [maskSequences]
  | cons x xs ih =>
    obtain ⟨hxAllowed, hxLower, hxUsed⟩ := hEach x (List.mem_cons_self ..)
    obtain ⟨hxTail, hTail⟩ := List.pairwise_cons.mp hPair
    simp only [List.length_cons, maskSequences]
    apply List.mem_flatMap.mpr
    refine ⟨x, hxAllowed, ?_⟩
    rw [if_pos ⟨hxLower, hxUsed⟩]
    apply List.mem_map.mpr
    refine ⟨xs, ih x (used ||| x) ?_ hTail, rfl⟩
    intro m hm
    obtain ⟨hmAllowed, _, hmUsed⟩ := hEach m (List.mem_cons_of_mem x hm)
    obtain ⟨hmLower, hmDisjoint⟩ := hxTail m hm
    refine ⟨hmAllowed, hmLower, ?_⟩
    simp [Nat.and_or_distrib_left, hmUsed, hmDisjoint]

private def nonemptyMaskCount (xs : List Nat) : Nat := xs.countP fun x => x != 0

private def sidePartitions : List (List Nat) :=
  (maskSequences 5 0 0).filter fun xs => decide (4 ≤ nonemptyMaskCount xs)

private def approvedPatterns : List (List Nat) :=
  blockers.map fun b => List.ofFn (rootMaskCode ∘ b.rows)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem side_partitions_checked : sidePartitions.all (fun xs => decide (xs ∈ approvedPatterns)) = true := by
  decide +kernel

theorem side_partitions_count : sidePartitions.length = 62 := by decide +kernel

private theorem mask_code_bound (S : Finset Outside) : rootMaskCode S < 2 ^ 8 := by
  simpa [rootMaskCode] using (BitVec.ofBoolListLE (List.ofFn fun j : Outside => decide (j ∈ S))).isLt

private theorem mask_code_inter (S T : Finset Outside) :
    rootMaskCode S &&& rootMaskCode T = rootMaskCode (S ∩ T) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · let j : Outside := ⟨i, hi⟩
    change (rootMaskCode S &&& rootMaskCode T).testBit j.val = (rootMaskCode (S ∩ T)).testBit j.val
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;>
      simp [rootMaskCode_testBit, mem_inter, hs, ht]
  · have hPow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.testBit_and, Nat.testBit_eq_false_of_lt ((mask_code_bound S).trans_le hPow),
      Bool.false_and, Nat.testBit_eq_false_of_lt ((mask_code_bound (S ∩ T)).trans_le hPow)]

private theorem side_mask_admitted (z : Fin 256) :
    z.val &&& 28 = z.val ∨ z.val &&& 224 = z.val → z.val ∈ sideMasks := by
  have hFinite : ∀ z : Fin 256,
      z.val &&& 28 = z.val ∨ z.val &&& 224 = z.val → z.val ∈ sideMasks := by decide +kernel
  exact hFinite z

private theorem row_mask_admitted (S : Finset Outside)
    (hShape : S ⊆ ({2, 3, 4} : Finset Outside) ∨ S ⊆ ({5, 6, 7} : Finset Outside)) :
    rootMaskCode S ∈ sideMasks := by
  apply side_mask_admitted ⟨rootMaskCode S, mask_code_bound S⟩
  change rootMaskCode S &&& 28 = rootMaskCode S ∨ rootMaskCode S &&& 224 = rootMaskCode S
  rcases hShape with hA | hB
  · left
    rw [← (show rootMaskCode ({2, 3, 4} : Finset Outside) = 28 by decide), mask_code_inter,
      inter_eq_left.mpr hA]
  · right
    rw [← (show rootMaskCode ({5, 6, 7} : Finset Outside) = 224 by decide), mask_code_inter,
      inter_eq_left.mpr hB]

private theorem nonempty_mask_count (rows : Rows) :
    nonemptyMaskCount (List.ofFn (rootMaskCode ∘ rows)) =
      (univ.filter (fun i => (rows i).Nonempty)).card := by
  have hZero : rootMaskCode (∅ : Finset Outside) = 0 := by decide
  have hTest (i : Old) : rootMaskCode (rows i) ≠ 0 ↔ (rows i).Nonempty := by
    rw [nonempty_iff_ne_empty, ← hZero]
    exact not_congr rootMaskCode_injective.eq_iff
  rw [nonemptyMaskCount, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  congr 1
  ext i
  simp [hTest]

/-- Sorted pairwise disjoint side masks with at least four nonempty rows
lie in one of the checked representative orbits. -/
theorem represented_of_disjoint_side_masks {rows : Rows}
    (hSorted : Monotone (rootMaskCode ∘ rows))
    (hShape : ∀ i, rows i ⊆ ({2, 3, 4} : Finset Outside) ∨ rows i ⊆ ({5, 6, 7} : Finset Outside))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (rows i) (rows j))
    (hCount : 4 ≤ (univ.filter fun i => (rows i).Nonempty).card) :
    ∃ r, Nonempty (graph (representativeRows r) ≃g graph rows) := by
  classical
  let xs := List.ofFn (rootMaskCode ∘ rows)
  have hRows : xs ∈ maskSequences 5 0 0 := by
    have hLength : xs.length = 5 := by simp [xs]
    rw [← hLength]
    apply maskSequences_complete
    · intro m hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact ⟨row_mask_admitted (rows i) (hShape i), Nat.zero_le _, Nat.and_zero _⟩
    · apply List.pairwise_ofFn.mpr
      intro i j hij
      refine ⟨hSorted hij.le, ?_⟩
      change rootMaskCode (rows j) &&& rootMaskCode (rows i) = 0
      rw [mask_code_inter, disjoint_iff_inter_eq_empty.mp (hDisjoint j i (ne_of_gt hij))]
      decide
  have hPart : xs ∈ sidePartitions := by
    have hNonempty := nonempty_mask_count rows
    change nonemptyMaskCount xs = _ at hNonempty
    simpa only [sidePartitions, List.mem_filter, decide_eq_true_eq, hNonempty] using And.intro hRows hCount
  have hApproved := of_decide_eq_true (List.all_eq_true.mp side_partitions_checked xs hPart)
  obtain ⟨b, hb, hxs⟩ := List.mem_map.mp hApproved
  have hRowsEq : b.rows = rows := by
    have hCode : rootMaskCode ∘ b.rows = rootMaskCode ∘ rows := List.ofFn_injective hxs
    exact funext fun i => rootMaskCode_injective (congrFun hCode i)
  rw [← hRowsEq]
  exact ⟨b.representative, b.represents (List.all_eq_true.mp blockers_approved b hb)⟩

end Erdos151.Order67.RootCoverageGroup250
