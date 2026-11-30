import Order67Reduction
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Effective bare-degree bounds

At omitted highs the packing bound charges retained low contacts at the marked vertices
and shortages of high contacts at the other vertices.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The number of bare contacts from `v` into `I`. -/
noncomputable def bareContacts (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (I.filter (Bare G v)).card

private theorem reverseBare {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

private theorem bareDegree_high_split {I H : Finset (Fin n)} (hI : G.IsIndepSet I) :
    (∑ x ∈ I ∩ H, bareDegree G x) =
      (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) +
        ∑ y ∈ H \ I, bareContacts G (I ∩ H) y := by
  classical
  let S := I ∩ H
  let Y := H \ I
  have hAt (x : Fin n) (hx : x ∈ S) :
      bareDegree G x = bareContacts G (univ \ H) x + (Y.bipartiteAbove (Bare G) x).card := by
    have hxI : x ∈ I := (mem_inter.mp hx).1
    let B := univ.filter (Bare G x)
    have hHigh : (B.filter fun y => y ∈ H) = Y.bipartiteAbove (Bare G) x := by
      ext y
      simp only [B, Y, mem_filter, mem_univ, true_and, mem_bipartiteAbove, mem_sdiff]
      exact ⟨fun ⟨hxy, hy⟩ => ⟨⟨hy, fun hyI => hI hxI hyI hxy.1.ne hxy.1⟩, hxy⟩,
        fun ⟨hy, hxy⟩ => ⟨hxy, hy.1⟩⟩
    have hLow : (B.filter fun y => y ∉ H) = (univ \ H).filter (Bare G x) := by
      ext y
      simp [B, and_comm]
    have hPart := card_filter_add_card_filter_not (s := B) (fun y => y ∈ H)
    rw [hHigh, hLow] at hPart
    simpa [B, bareDegree, bareContacts, Nat.add_comm] using hPart.symm
  have hCut : (∑ x ∈ S, (Y.bipartiteAbove (Bare G) x).card) = ∑ y ∈ Y, bareContacts G S y := by
    calc
      _ = ∑ y ∈ Y, (S.bipartiteBelow (Bare G) y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)
      _ = _ := by
        apply sum_congr rfl
        intro y _
        congr 1
        ext x
        simp only [mem_bipartiteBelow, mem_filter]
        exact and_congr_right (fun _ => ⟨reverseBare, reverseBare⟩)
  change (∑ x ∈ S, bareDegree G x) = (∑ x ∈ S, bareContacts G (univ \ H) x) +
    ∑ y ∈ Y, bareContacts G S y
  rw [sum_congr rfl hAt, sum_add_distrib, hCut]

/-- Effective bare-degree cap with separate charges for marked and unmarked omissions. -/
theorem bare_packing_marked_cap {I H : Finset (Fin n)} (M : Finset (Fin n))
    (hI : G.IsIndepSet I) (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5) :
    (∑ x ∈ I, bareDegree G x) +
        (∑ y ∈ H \ I, if y ∈ M then bareContacts G (I \ H) y
          else 2 - bareContacts G (I ∩ H) y) ≤
      5 * (I \ H).card + (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) + 2 * (H \ I).card +
        ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
  classical
  let S := I ∩ H
  let L := I \ H
  let Y := H \ I
  let charge (y : Fin n) := if y ∈ M then bareContacts G L y else 2 - bareContacts G S y
  have hDisj : Disjoint L S := Finset.disjoint_left.mpr (by
    intro x hxL hxS
    exact (mem_sdiff.mp hxL).2 (mem_inter.mp hxS).2)
  have hUnion : L ∪ S = I := by
    ext x
    simp only [L, S, mem_union, mem_sdiff, mem_inter]
    tauto
  have hContact (y : Fin n) : bareContacts G L y + bareContacts G S y = bareContacts G I y := by
    unfold bareContacts
    have hDisj' : Disjoint (L.filter (Bare G y)) (S.filter (Bare G y)) :=
      hDisj.mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint hDisj', ← filter_union, hUnion]
  have hPoint (y : Fin n) : bareContacts G S y + charge y ≤ 2 + (bareContacts G I y - 2) := by
    have hSplit := hContact y
    unfold charge
    by_cases hy : y ∈ M
    · rw [if_pos hy]
      omega
    · rw [if_neg hy]
      omega
  have hCharges := sum_le_sum (s := Y) (fun y _ => hPoint y)
  rw [sum_add_distrib, sum_add_distrib] at hCharges
  have hTwo : (∑ y ∈ Y, (2 : ℕ)) = 2 * Y.card := by simp [Nat.mul_comm]
  rw [hTwo] at hCharges
  have hOut : Y ⊆ univ \ I := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩
  have hExcess : (∑ y ∈ Y, (bareContacts G I y - 2)) ≤ ∑ y ∈ univ \ I, (bareContacts G I y - 2) :=
    sum_le_sum_of_subset_of_nonneg hOut (fun _ _ _ => Nat.zero_le _)
  have hLowSum : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    calc
      _ ≤ ∑ x ∈ L, (5 : ℕ) := sum_le_sum hLow
      _ = _ := by simp [Nat.mul_comm]
  have hDegree : (∑ x ∈ I, bareDegree G x) =
      (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareContacts G (univ \ H) x) +
        ∑ y ∈ Y, bareContacts G S y := by
    calc
      _ = ∑ x ∈ L ∪ S, bareDegree G x := by rw [hUnion]
      _ = _ := by rw [sum_union hDisj, bareDegree_high_split hI]; simp [S, Y, Nat.add_assoc]
  change (∑ x ∈ I, bareDegree G x) + (∑ y ∈ Y, charge y) ≤
    5 * L.card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * Y.card +
      ∑ y ∈ univ \ I, (bareContacts G I y - 2)
  rw [hDegree]
  omega

end Erdos151.Order67
