import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting and duplicate-pair constraints for links on the triangle component. -/
namespace Erdos151.Order67

open Finset

theorem link_incidence_sum {A V : Type*} [DecidableEq V] (anchors : Finset A) (vertices : Finset V)
    (link : A → Finset V) (hSub : ∀ a ∈ anchors, link a ⊆ vertices) :
    (∑ a ∈ anchors, (link a).card) = ∑ v ∈ vertices, (anchors.filter fun a => v ∈ link a).card := by
  classical
  have hLeft (a : A) (ha : a ∈ anchors) : (link a).card =
      ∑ v ∈ vertices, if v ∈ link a then (1 : Nat) else 0 := by
    rw [← sum_filter]
    have hEq : (vertices.filter fun v => v ∈ link a) = link a := by
      ext v
      exact mem_filter.trans ⟨And.right, fun h => ⟨hSub a ha h, h⟩⟩
    simp [hEq]
  have hRight (v : V) : (anchors.filter fun a => v ∈ link a).card =
      ∑ a ∈ anchors, if v ∈ link a then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  calc
    _ = ∑ a ∈ anchors, ∑ v ∈ vertices, if v ∈ link a then (1 : Nat) else 0 := sum_congr rfl hLeft
    _ = ∑ v ∈ vertices, ∑ a ∈ anchors, if v ∈ link a then (1 : Nat) else 0 := sum_comm
    _ = _ := sum_congr rfl fun v _ => (hRight v).symm

/-- Three links of size at most two cannot cover all three vertices twice
if every two-vertex link must occur at least twice. -/
theorem duplicate_triangle_links_need_four {A V : Type*} [DecidableEq A] [DecidableEq V]
    (anchors : Finset A) (vertices : Finset V) (link : A → Finset V)
    (hThree : vertices.card = 3) (hSub : ∀ a ∈ anchors, link a ⊆ vertices)
    (hCover : ∀ v ∈ vertices, 2 ≤ (anchors.filter fun a => v ∈ link a).card)
    (hWidth : ∀ a ∈ anchors, (link a).card ≤ 2)
    (hTwice : ∀ a ∈ anchors, (link a).card = 2 → ∃ b ∈ anchors.erase a, link b = link a) :
    4 ≤ anchors.card := by
  classical
  by_contra! hSmall
  have hLow : 6 ≤ ∑ a ∈ anchors, (link a).card := by
    rw [link_incidence_sum anchors vertices link hSub]
    simpa [hThree] using sum_le_sum hCover
  have hHigh : (∑ a ∈ anchors, (link a).card) ≤ 2 * anchors.card := by
    simpa [Nat.mul_comm] using sum_le_sum hWidth
  have hCount : anchors.card = 3 := by omega
  have hSum : (∑ a ∈ anchors, (link a).card) = ∑ _a ∈ anchors, (2 : Nat) := by
    calc
      _ = 6 := by omega
      _ = _ := by simp [hCount]
  have hPair := (sum_eq_sum_iff_of_le hWidth).mp hSum
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < anchors.card by omega)
  obtain ⟨b, hb, hba⟩ := hTwice a ha (hPair a ha)
  have hSame (c : A) (hc : c ∈ anchors) : link c = link a := by
    by_contra hDiff
    obtain ⟨d, hd, hdc⟩ := hTwice c hc (hPair c hc)
    have hab : a ≠ b := (mem_erase.mp hb).1.symm
    have hca : c ≠ a := fun eq => hDiff (congrArg link eq)
    have hcb : c ≠ b := fun eq => hDiff ((congrArg link eq).trans hba)
    have hda : d ≠ a := fun eq => hDiff (hdc.symm.trans (congrArg link eq))
    have hdb : d ≠ b := fun eq => hDiff ((hdc.symm.trans (congrArg link eq)).trans hba)
    have hcd : c ≠ d := (mem_erase.mp hd).1.symm
    have hFour : ({a, b, c, d} : Finset A).card = 4 := by simp [hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd]
    have hInc : ({a, b, c, d} : Finset A) ⊆ anchors := insert_subset ha
      (insert_subset (mem_of_mem_erase hb) (insert_subset hc (singleton_subset_iff.mpr (mem_of_mem_erase hd))))
    have h := card_le_card hInc
    rw [hFour, hCount] at h
    omega
  have hMiss : ¬ vertices ⊆ link a := by
    intro h
    have hc := card_le_card h
    rw [hThree, hPair a ha] at hc
    omega
  obtain ⟨v, hv, hNot⟩ := not_subset.mp hMiss
  have hEmpty : (anchors.filter fun c => v ∈ link c) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact hNot ((hSame c (mem_filter.mp hc).1) ▸ (mem_filter.mp hc).2)
  have h := hCover v hv
  rw [hEmpty, card_empty] at h
  omega

end Erdos151.Order67
