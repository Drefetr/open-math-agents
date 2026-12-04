import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Order67EightMarkCoverageCertificate

/-!
# Complete finite bridge for one closed eight-spoke profile

This module supplies the missing interpretation of the 77 clauses in the
existing eight-mark resolution certificate. Its high graph has outside masks
(0, 8, 16, 34, 36, 24), daughter counts (2, 1, 1, 2, 2, 0), and outside low-spoke
counts (7, 7, 7, 6, 6, 7). It does not assert completeness of the full order-67
census or of the separate four-(9,7)-mark incidence encodings.

The finite checks classify actual independent supports and the neighborhood
of a common low. Each input clause is then proved from the stated contact
and overlap inequalities, before the existing resolution theorem is used.
All finite evaluation uses kernel reduction.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
namespace Erdos151.Order67.EightMarkBridge

open Finset
open scoped BigOperators

-- Prefer bounded finite-set quantifiers to enumerating the entire ambient Fintype.
attribute [local instance 2000] Finset.decidableDforallFinset

def highNeighbors (i : Fin 14) : Finset (Fin 14) :=
  match i.val with
  | 0 => {6,7}
  | 1 => {3,8}
  | 2 => {4,9}
  | 3 => {1,5,10,11}
  | 4 => {2,5,12,13}
  | 5 => {3,4}
  | 6 => {0}
  | 7 => {0}
  | 8 => {1}
  | 9 => {2}
  | 10 => {3}
  | 11 => {3}
  | 12 => {4}
  | _ => {4}

def lowSpokes (i : Fin 14) : Nat := if i.val = 3 ∨ i.val = 4 then 6 else if i.val < 6 then 7 else 8

def cross (S : Finset (Fin 14)) (i : Fin 14) : Nat := (S ∩ highNeighbors i).card

def independent (S : Finset (Fin 14)) : Prop := ∀ i ∈ S, Disjoint S (highNeighbors i)
instance (S : Finset (Fin 14)) : Decidable (independent S) := inferInstanceAs (Decidable (∀ i ∈ S, Disjoint S (highNeighbors i)))

/-- The eight terminal sources used by the already certified clause core. -/
def source (i : Fin 8) : Fin 14 :=
  match i.val with
  | 0 => 3 | 1 => 4 | 2 => 6 | 3 => 7
  | 4 => 8 | 5 => 9 | 6 => 10 | _ => 11

def width (i : Fin 8) : Nat := if i.val < 2 then 8 else 7

def slots (i : Fin 8) : Nat := if i.val < 2 then 2 else 3

def rawBound (i : Fin 8) (S : Finset (Fin 14)) : Nat :=
  5 * (12 - width i) + ∑ x ∈ S, ((highNeighbors x).card + lowSpokes x)

def highExcess (i : Fin 8) (S : Finset (Fin 14)) : Nat :=
  ∑ x ∈ (univ \ S).erase (source i), (cross S x - 2)

def centerExcess (i : Fin 8) : Nat :=
  (highNeighbors (source i)).card + (12 - width i) - 2

def allowance (i : Fin 8) (S : Finset (Fin 14)) : Nat :=
  rawBound i S - 84 - centerExcess i - highExcess i S

/-- Graph-theoretic support conditions, before choosing any SAT variables. -/
def Terminal (i : Fin 8) (S : Finset (Fin 14)) : Prop :=
  S.card = width i ∧ source i ∉ S ∧ highNeighbors (source i) ⊆ S ∧ independent S ∧
  84 + centerExcess i + highExcess i S ≤ rawBound i S ∧
  84 + (12 - width i) + (∑ x ∈ S, (8 - lowSpokes x)) +
    (∑ x ∈ (univ \ S).erase (source i), (2 - cross S x)) ≤ 60 + width i + 28

instance (i : Fin 8) (S : Finset (Fin 14)) : Decidable (Terminal i S) := by
  unfold Terminal
  infer_instance

/-- A low common neighbor of highs 4 and 8 has an independent high neighborhood
of size at most five. -/
def LowMask (L : Finset (Fin 14)) : Prop :=
  independent L ∧ L.card ≤ 5 ∧ 4 ∈ L ∧ 8 ∈ L

instance (L : Finset (Fin 14)) : Decidable (LowMask L) := by
  unfold LowMask
  infer_instance

def supportOptions (i : Fin 8) : List (Finset (Fin 14)) :=
  match i.val with
  | 0 => [{1, 2, 5, 6, 7, 10, 11, 12}, {1, 5, 6, 7, 9, 10, 11, 12}, {1, 2, 5, 6, 7, 10, 11, 13}, {1, 5, 6, 7, 9, 10, 11, 13}, {0, 1, 2, 5, 10, 11, 12, 13}, {1, 2, 5, 6, 10, 11, 12, 13}, {1, 2, 5, 7, 10, 11, 12, 13}, {1, 5, 6, 7, 10, 11, 12, 13}, {0, 1, 5, 9, 10, 11, 12, 13}, {1, 5, 6, 9, 10, 11, 12, 13}, {1, 5, 7, 9, 10, 11, 12, 13}]
  | 1 => [{1, 2, 5, 6, 7, 10, 12, 13}, {2, 5, 6, 7, 8, 10, 12, 13}, {1, 2, 5, 6, 7, 11, 12, 13}, {2, 5, 6, 7, 8, 11, 12, 13}, {0, 1, 2, 5, 10, 11, 12, 13}, {1, 2, 5, 6, 10, 11, 12, 13}, {1, 2, 5, 7, 10, 11, 12, 13}, {2, 5, 6, 7, 10, 11, 12, 13}, {0, 2, 5, 8, 10, 11, 12, 13}, {2, 5, 6, 8, 10, 11, 12, 13}, {2, 5, 7, 8, 10, 11, 12, 13}]
  | 2 => [{0, 8, 9, 10, 11, 12, 13}]
  | 3 => [{0, 8, 9, 10, 11, 12, 13}]
  | 4 => [{1, 4, 6, 7, 9, 10, 11}, {1, 6, 7, 9, 10, 12, 13}, {1, 6, 7, 9, 11, 12, 13}]
  | 5 => [{2, 6, 7, 8, 10, 11, 12}, {2, 6, 7, 8, 10, 11, 13}, {2, 3, 6, 7, 8, 12, 13}]
  | 6 => [{2, 3, 6, 7, 8, 12, 13}, {3, 6, 7, 8, 9, 12, 13}]
  | _ => [{2, 3, 6, 7, 8, 12, 13}, {3, 6, 7, 8, 9, 12, 13}]

def maskOptions : List (Finset (Fin 14)) :=
  [{4, 8}, {4, 8, 11}, {4, 8, 10}, {4, 8, 10, 11}, {4, 8, 9}, {4, 8, 9, 11}, {4, 8, 9, 10}, {4, 8, 9, 10, 11}, {4, 7, 8}, {4, 7, 8, 11}, {4, 7, 8, 10}, {4, 7, 8, 10, 11}, {4, 7, 8, 9}, {4, 7, 8, 9, 11}, {4, 7, 8, 9, 10}, {4, 6, 8}, {4, 6, 8, 11}, {4, 6, 8, 10}, {4, 6, 8, 10, 11}, {4, 6, 8, 9}, {4, 6, 8, 9, 11}, {4, 6, 8, 9, 10}, {4, 6, 7, 8}, {4, 6, 7, 8, 11}, {4, 6, 7, 8, 10}, {4, 6, 7, 8, 9}, {3, 4, 8}, {3, 4, 8, 9}, {3, 4, 7, 8}, {3, 4, 7, 8, 9}, {3, 4, 6, 8}, {3, 4, 6, 8, 9}, {3, 4, 6, 7, 8}, {0, 4, 8}, {0, 4, 8, 11}, {0, 4, 8, 10}, {0, 4, 8, 10, 11}, {0, 4, 8, 9}, {0, 4, 8, 9, 11}, {0, 4, 8, 9, 10}, {0, 3, 4, 8}, {0, 3, 4, 8, 9}]

/-- Exhaustive classification of every actual support satisfying the graph
conditions. The kernel checks all finite sets; this is not an imported search log. -/
private def allowed (forced : Finset (Fin 14)) : Finset (Fin 14) :=
  univ.filter fun x => ∀ y ∈ forced, x ∉ highNeighbors y

private theorem independent_subset_allowed {S forced : Finset (Fin 14)}
    (hI : independent S) (hForced : forced ⊆ S) : S ⊆ allowed forced := by
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro y hy
  exact Finset.disjoint_left.mp (hI y (hForced hy)) hx

private theorem terminal_check (i : Fin 8) :
    ∀ T ∈ ((allowed (highNeighbors (source i))) \ highNeighbors (source i)).powersetCard
      (width i - (highNeighbors (source i)).card),
      Terminal i (T ∪ highNeighbors (source i)) →
        (T ∪ highNeighbors (source i)) ∈ supportOptions i := by
  fin_cases i <;> decide +kernel

theorem terminal_support_complete (i : Fin 8) (S : Finset (Fin 14))
    (h : Terminal i S) : S ∈ supportOptions i := by
  have hForced := h.2.2.1
  have hI := h.2.2.2.1
  have hSub : S \ highNeighbors (source i) ⊆
      allowed (highNeighbors (source i)) \ highNeighbors (source i) :=
    sdiff_subset_sdiff (independent_subset_allowed hI hForced) (Subset.refl _)
  have hSize : (S \ highNeighbors (source i)).card =
      width i - (highNeighbors (source i)).card := by
    rw [card_sdiff_of_subset hForced, h.1]
  have hMem := mem_powersetCard.mpr ⟨hSub, hSize⟩
  have hUnion : (S \ highNeighbors (source i)) ∪ highNeighbors (source i) = S :=
    sdiff_union_of_subset hForced
  simpa only [hUnion] using terminal_check i (S \ highNeighbors (source i)) hMem
    (hUnion.symm ▸ h)

private theorem low_mask_check :
    ∀ T ∈ ((allowed {4, 8}) \ {4, 8}).powerset,
      LowMask (T ∪ {4, 8}) → (T ∪ {4, 8}) ∈ maskOptions := by
  decide +kernel

/-- Exhaustive classification of the possible common low neighborhoods. -/
theorem low_mask_complete (L : Finset (Fin 14)) (h : LowMask L) : L ∈ maskOptions := by
  have hForced : ({4, 8} : Finset (Fin 14)) ⊆ L := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h.2.2.1
    · exact h.2.2.2
  have hSub : L \ {4, 8} ⊆ allowed {4, 8} \ {4, 8} :=
    sdiff_subset_sdiff (independent_subset_allowed h.1 hForced) (Subset.refl _)
  have hUnion : (L \ {4, 8}) ∪ {4, 8} = L := sdiff_union_of_subset hForced
  simpa only [hUnion] using low_mask_check (L \ {4, 8}) (mem_powerset.mpr hSub)
    (hUnion.symm ▸ h)

/-- A named variable means exactly equality to the corresponding physical
support or common-low neighborhood. Auxiliary solver variables are absent. -/
def assignment (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14)) : Nat → Bool
  | 466 => decide (selected 0 = {1, 2, 5, 6, 7, 10, 11, 12})
  | 467 => decide (selected 0 = {1, 5, 6, 7, 9, 10, 11, 12})
  | 468 => decide (selected 0 = {1, 2, 5, 6, 7, 10, 11, 13})
  | 469 => decide (selected 0 = {1, 5, 6, 7, 9, 10, 11, 13})
  | 470 => decide (selected 0 = {0, 1, 2, 5, 10, 11, 12, 13})
  | 471 => decide (selected 0 = {1, 2, 5, 6, 10, 11, 12, 13})
  | 472 => decide (selected 0 = {1, 2, 5, 7, 10, 11, 12, 13})
  | 473 => decide (selected 0 = {1, 5, 6, 7, 10, 11, 12, 13})
  | 474 => decide (selected 0 = {0, 1, 5, 9, 10, 11, 12, 13})
  | 475 => decide (selected 0 = {1, 5, 6, 9, 10, 11, 12, 13})
  | 476 => decide (selected 0 = {1, 5, 7, 9, 10, 11, 12, 13})
  | 477 => decide (selected 1 = {1, 2, 5, 6, 7, 10, 12, 13})
  | 478 => decide (selected 1 = {2, 5, 6, 7, 8, 10, 12, 13})
  | 479 => decide (selected 1 = {1, 2, 5, 6, 7, 11, 12, 13})
  | 480 => decide (selected 1 = {2, 5, 6, 7, 8, 11, 12, 13})
  | 481 => decide (selected 1 = {0, 1, 2, 5, 10, 11, 12, 13})
  | 482 => decide (selected 1 = {1, 2, 5, 6, 10, 11, 12, 13})
  | 483 => decide (selected 1 = {1, 2, 5, 7, 10, 11, 12, 13})
  | 484 => decide (selected 1 = {2, 5, 6, 7, 10, 11, 12, 13})
  | 485 => decide (selected 1 = {0, 2, 5, 8, 10, 11, 12, 13})
  | 486 => decide (selected 1 = {2, 5, 6, 8, 10, 11, 12, 13})
  | 487 => decide (selected 1 = {2, 5, 7, 8, 10, 11, 12, 13})
  | 493 => decide (selected 2 = {0, 8, 9, 10, 11, 12, 13})
  | 494 => decide (selected 3 = {0, 8, 9, 10, 11, 12, 13})
  | 495 => decide (selected 4 = {1, 4, 6, 7, 9, 10, 11})
  | 496 => decide (selected 4 = {1, 6, 7, 9, 10, 12, 13})
  | 497 => decide (selected 4 = {1, 6, 7, 9, 11, 12, 13})
  | 498 => decide (selected 5 = {2, 6, 7, 8, 10, 11, 12})
  | 499 => decide (selected 5 = {2, 6, 7, 8, 10, 11, 13})
  | 500 => decide (selected 5 = {2, 3, 6, 7, 8, 12, 13})
  | 501 => decide (selected 6 = {2, 3, 6, 7, 8, 12, 13})
  | 502 => decide (selected 6 = {3, 6, 7, 8, 9, 12, 13})
  | 503 => decide (selected 7 = {2, 3, 6, 7, 8, 12, 13})
  | 504 => decide (selected 7 = {3, 6, 7, 8, 9, 12, 13})
  | 888 => decide (low = {4, 8})
  | 889 => decide (low = {4, 8, 11})
  | 890 => decide (low = {4, 8, 10})
  | 891 => decide (low = {4, 8, 10, 11})
  | 892 => decide (low = {4, 8, 9})
  | 893 => decide (low = {4, 8, 9, 11})
  | 894 => decide (low = {4, 8, 9, 10})
  | 895 => decide (low = {4, 8, 9, 10, 11})
  | 904 => decide (low = {4, 7, 8})
  | 905 => decide (low = {4, 7, 8, 11})
  | 906 => decide (low = {4, 7, 8, 10})
  | 907 => decide (low = {4, 7, 8, 10, 11})
  | 908 => decide (low = {4, 7, 8, 9})
  | 909 => decide (low = {4, 7, 8, 9, 11})
  | 910 => decide (low = {4, 7, 8, 9, 10})
  | 919 => decide (low = {4, 6, 8})
  | 920 => decide (low = {4, 6, 8, 11})
  | 921 => decide (low = {4, 6, 8, 10})
  | 922 => decide (low = {4, 6, 8, 10, 11})
  | 923 => decide (low = {4, 6, 8, 9})
  | 924 => decide (low = {4, 6, 8, 9, 11})
  | 925 => decide (low = {4, 6, 8, 9, 10})
  | 933 => decide (low = {4, 6, 7, 8})
  | 934 => decide (low = {4, 6, 7, 8, 11})
  | 935 => decide (low = {4, 6, 7, 8, 10})
  | 936 => decide (low = {4, 6, 7, 8, 9})
  | 995 => decide (low = {3, 4, 8})
  | 996 => decide (low = {3, 4, 8, 9})
  | 999 => decide (low = {3, 4, 7, 8})
  | 1000 => decide (low = {3, 4, 7, 8, 9})
  | 1003 => decide (low = {3, 4, 6, 8})
  | 1004 => decide (low = {3, 4, 6, 8, 9})
  | 1007 => decide (low = {3, 4, 6, 7, 8})
  | 1554 => decide (low = {0, 4, 8})
  | 1555 => decide (low = {0, 4, 8, 11})
  | 1556 => decide (low = {0, 4, 8, 10})
  | 1557 => decide (low = {0, 4, 8, 10, 11})
  | 1558 => decide (low = {0, 4, 8, 9})
  | 1559 => decide (low = {0, 4, 8, 9, 11})
  | 1560 => decide (low = {0, 4, 8, 9, 10})
  | 1578 => decide (low = {0, 3, 4, 8})
  | 1579 => decide (low = {0, 3, 4, 8, 9})
  | _ => false

private theorem row_0_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 0 (selected 0)) :
    ∃ v ∈ [466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476], assignment selected low v = true := by
  have hc := terminal_support_complete 0 (selected 0) h
  change selected 0 ∈ [{1, 2, 5, 6, 7, 10, 11, 12}, {1, 5, 6, 7, 9, 10, 11, 12}, {1, 2, 5, 6, 7, 10, 11, 13}, {1, 5, 6, 7, 9, 10, 11, 13}, {0, 1, 2, 5, 10, 11, 12, 13}, {1, 2, 5, 6, 10, 11, 12, 13}, {1, 2, 5, 7, 10, 11, 12, 13}, {1, 5, 6, 7, 10, 11, 12, 13}, {0, 1, 5, 9, 10, 11, 12, 13}, {1, 5, 6, 9, 10, 11, 12, 13}, {1, 5, 7, 9, 10, 11, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨466, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨467, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨468, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨469, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨470, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨471, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨472, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨473, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨474, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨475, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨476, by decide, ?_⟩
    simp [assignment, h]

private theorem row_1_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 1 (selected 1)) :
    ∃ v ∈ [477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487], assignment selected low v = true := by
  have hc := terminal_support_complete 1 (selected 1) h
  change selected 1 ∈ [{1, 2, 5, 6, 7, 10, 12, 13}, {2, 5, 6, 7, 8, 10, 12, 13}, {1, 2, 5, 6, 7, 11, 12, 13}, {2, 5, 6, 7, 8, 11, 12, 13}, {0, 1, 2, 5, 10, 11, 12, 13}, {1, 2, 5, 6, 10, 11, 12, 13}, {1, 2, 5, 7, 10, 11, 12, 13}, {2, 5, 6, 7, 10, 11, 12, 13}, {0, 2, 5, 8, 10, 11, 12, 13}, {2, 5, 6, 8, 10, 11, 12, 13}, {2, 5, 7, 8, 10, 11, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨477, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨478, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨479, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨480, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨481, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨482, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨483, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨484, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨485, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨486, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨487, by decide, ?_⟩
    simp [assignment, h]

private theorem row_2_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 2 (selected 2)) :
    ∃ v ∈ [493], assignment selected low v = true := by
  have hc := terminal_support_complete 2 (selected 2) h
  change selected 2 ∈ [{0, 8, 9, 10, 11, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have h := hc
  refine ⟨493, by decide, ?_⟩
  simp [assignment, h]

private theorem row_3_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 3 (selected 3)) :
    ∃ v ∈ [494], assignment selected low v = true := by
  have hc := terminal_support_complete 3 (selected 3) h
  change selected 3 ∈ [{0, 8, 9, 10, 11, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have h := hc
  refine ⟨494, by decide, ?_⟩
  simp [assignment, h]

private theorem row_4_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 4 (selected 4)) :
    ∃ v ∈ [495, 496, 497], assignment selected low v = true := by
  have hc := terminal_support_complete 4 (selected 4) h
  change selected 4 ∈ [{1, 4, 6, 7, 9, 10, 11}, {1, 6, 7, 9, 10, 12, 13}, {1, 6, 7, 9, 11, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h
  · refine ⟨495, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨496, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨497, by decide, ?_⟩
    simp [assignment, h]

private theorem row_5_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 5 (selected 5)) :
    ∃ v ∈ [498, 499, 500], assignment selected low v = true := by
  have hc := terminal_support_complete 5 (selected 5) h
  change selected 5 ∈ [{2, 6, 7, 8, 10, 11, 12}, {2, 6, 7, 8, 10, 11, 13}, {2, 3, 6, 7, 8, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h
  · refine ⟨498, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨499, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨500, by decide, ?_⟩
    simp [assignment, h]

private theorem row_6_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 6 (selected 6)) :
    ∃ v ∈ [501, 502], assignment selected low v = true := by
  have hc := terminal_support_complete 6 (selected 6) h
  change selected 6 ∈ [{2, 3, 6, 7, 8, 12, 13}, {3, 6, 7, 8, 9, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h
  · refine ⟨501, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨502, by decide, ?_⟩
    simp [assignment, h]

private theorem row_7_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : Terminal 7 (selected 7)) :
    ∃ v ∈ [503, 504], assignment selected low v = true := by
  have hc := terminal_support_complete 7 (selected 7) h
  change selected 7 ∈ [{2, 3, 6, 7, 8, 12, 13}, {3, 6, 7, 8, 9, 12, 13}] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h
  · refine ⟨503, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨504, by decide, ?_⟩
    simp [assignment, h]

private theorem low_covered (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (h : LowMask low) :
    ∃ v ∈ [888, 889, 890, 891, 892, 893, 894, 895, 904, 905, 906, 907, 908, 909, 910, 919, 920, 921, 922, 923, 924, 925, 933, 934, 935, 936, 995, 996, 999, 1000, 1003, 1004, 1007, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1578, 1579], assignment selected low v = true := by
  have hc := low_mask_complete low h
  simp only [maskOptions, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨888, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨889, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨890, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨891, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨892, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨893, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨894, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨895, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨904, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨905, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨906, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨907, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨908, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨909, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨910, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨919, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨920, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨921, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨922, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨923, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨924, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨925, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨933, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨934, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨935, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨936, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨995, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨996, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨999, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1000, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1003, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1004, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1007, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1554, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1555, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1556, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1557, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1558, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1559, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1560, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1578, by decide, ?_⟩
    simp [assignment, h]
  · refine ⟨1579, by decide, ?_⟩
    simp [assignment, h]

private theorem false_or_false (a b : Bool) (h : a = true → b = true → False) :
    a = false ∨ b = false := by
  cases a <;> cases b <;> simp_all

/-- Every forbidden clause follows from support overlap or the common low's
actual contact count. No clause-satisfaction premise is assumed. -/
theorem assignment_satisfies (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (hTerminal : ∀ i, Terminal i (selected i)) (hLow : LowMask low)
    (hOverlap : ∀ i j, source j ∈ selected i →
      (selected i ∩ selected j).card ≤ slots j + allowance i (selected i))
    (hLowFits : ∀ i, (selected i ∩ low).card ≤ allowance i (selected i) + 2)
    (hNoSingleton : ∀ i, source i ∈ low → (selected i ∩ low).card ≠ 1) :
    eightMarkCoverageCore.covered (assignment selected low) := by
  refine ⟨?_, ?_, ?_⟩
  · intro group hg
    simp only [eightMarkCoverageCore, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_0_covered selected low (hTerminal 0)
    · exact row_1_covered selected low (hTerminal 1)
    · exact row_2_covered selected low (hTerminal 2)
    · exact row_3_covered selected low (hTerminal 3)
    · exact row_4_covered selected low (hTerminal 4)
    · exact row_5_covered selected low (hTerminal 5)
    · exact row_6_covered selected low (hTerminal 6)
    · exact row_7_covered selected low (hTerminal 7)
  · intro group hg
    simp only [eightMarkCoverageCore, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst group
    exact low_covered selected low hLow
  · intro pair hp
    simp only [eightMarkCoverageCore, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 2, 5, 6, 7, 10, 11, 12} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ selected 5 := by rw [hB]; decide
      have hBound := hOverlap 5 0 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 3, 6, 7, 8, 12, 13} ∩ {1, 2, 5, 6, 7, 10, 11, 12} : Finset (Fin 14)).card ≤
        slots 0 + allowance 5 {2, 3, 6, 7, 8, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 5, 6, 7, 9, 10, 11, 12} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ selected 5 := by rw [hB]; decide
      have hBound := hOverlap 5 0 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 3, 6, 7, 8, 12, 13} ∩ {1, 5, 6, 7, 9, 10, 11, 12} : Finset (Fin 14)).card ≤
        slots 0 + allowance 5 {2, 3, 6, 7, 8, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 2, 5, 6, 7, 10, 11, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ selected 5 := by rw [hB]; decide
      have hBound := hOverlap 5 0 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 3, 6, 7, 8, 12, 13} ∩ {1, 2, 5, 6, 7, 10, 11, 13} : Finset (Fin 14)).card ≤
        slots 0 + allowance 5 {2, 3, 6, 7, 8, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 5, 6, 7, 9, 10, 11, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ selected 5 := by rw [hB]; decide
      have hBound := hOverlap 5 0 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 3, 6, 7, 8, 12, 13} ∩ {1, 5, 6, 7, 9, 10, 11, 13} : Finset (Fin 14)).card ≤
        slots 0 + allowance 5 {2, 3, 6, 7, 8, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {0, 1, 2, 5, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ selected 5 := by rw [hB]; decide
      have hBound := hOverlap 5 0 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 3, 6, 7, 8, 12, 13} ∩ {0, 1, 2, 5, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 0 + allowance 5 {2, 3, 6, 7, 8, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 2, 5, 6, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 2 ∈ selected 0 := by rw [hA]; decide
      have hBound := hOverlap 0 2 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 2, 5, 6, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 2 + allowance 0 {1, 2, 5, 6, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 2, 5, 7, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 3 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 3 ∈ selected 0 := by rw [hA]; decide
      have hBound := hOverlap 0 3 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 2, 5, 7, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 3 + allowance 0 {1, 2, 5, 7, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 5, 6, 7, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ selected 5 := by rw [hB]; decide
      have hBound := hOverlap 5 0 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 3, 6, 7, 8, 12, 13} ∩ {1, 5, 6, 7, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 0 + allowance 5 {2, 3, 6, 7, 8, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 5, 6, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 2 ∈ selected 0 := by rw [hA]; decide
      have hBound := hOverlap 0 2 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 5, 6, 9, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 2 + allowance 0 {1, 5, 6, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {1, 5, 7, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 3 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 3 ∈ selected 0 := by rw [hA]; decide
      have hBound := hOverlap 0 3 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 5, 7, 9, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 3 + allowance 0 {1, 5, 7, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {1, 2, 5, 6, 7, 10, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ selected 4 := by rw [hB]; decide
      have hBound := hOverlap 4 1 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {1, 2, 5, 6, 7, 10, 12, 13} : Finset (Fin 14)).card ≤
        slots 1 + allowance 4 {1, 4, 6, 7, 9, 10, 11})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {2, 5, 6, 7, 8, 10, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ selected 4 := by rw [hB]; decide
      have hBound := hOverlap 4 1 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {2, 5, 6, 7, 8, 10, 12, 13} : Finset (Fin 14)).card ≤
        slots 1 + allowance 4 {1, 4, 6, 7, 9, 10, 11})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {1, 2, 5, 6, 7, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ selected 4 := by rw [hB]; decide
      have hBound := hOverlap 4 1 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {1, 2, 5, 6, 7, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 1 + allowance 4 {1, 4, 6, 7, 9, 10, 11})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {2, 5, 6, 7, 8, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ selected 4 := by rw [hB]; decide
      have hBound := hOverlap 4 1 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {2, 5, 6, 7, 8, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 1 + allowance 4 {1, 4, 6, 7, 9, 10, 11})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 1, 2, 5, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ selected 4 := by rw [hB]; decide
      have hBound := hOverlap 4 1 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {0, 1, 2, 5, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 1 + allowance 4 {1, 4, 6, 7, 9, 10, 11})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {1, 2, 5, 6, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 2 ∈ selected 1 := by rw [hA]; decide
      have hBound := hOverlap 1 2 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 2, 5, 6, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 2 + allowance 1 {1, 2, 5, 6, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {1, 2, 5, 7, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 3 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 3 ∈ selected 1 := by rw [hA]; decide
      have hBound := hOverlap 1 3 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 2, 5, 7, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 3 + allowance 1 {1, 2, 5, 7, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {2, 5, 6, 7, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ selected 4 := by rw [hB]; decide
      have hBound := hOverlap 4 1 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {2, 5, 6, 7, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 1 + allowance 4 {1, 4, 6, 7, 9, 10, 11})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {2, 5, 6, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 2 ∈ selected 1 := by rw [hA]; decide
      have hBound := hOverlap 1 2 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 5, 6, 8, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 2 + allowance 1 {2, 5, 6, 8, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {2, 5, 7, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 3 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 3 ∈ selected 1 := by rw [hA]; decide
      have hBound := hOverlap 1 3 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({2, 5, 7, 8, 10, 11, 12, 13} ∩ {0, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 3 + allowance 1 {2, 5, 7, 8, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 6, 7, 9, 10, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 4 ∈ selected 2 := by rw [hA]; decide
      have hBound := hOverlap 2 4 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {1, 6, 7, 9, 10, 12, 13} : Finset (Fin 14)).card ≤
        slots 4 + allowance 2 {0, 8, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 4 = {1, 6, 7, 9, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 4 ∈ selected 2 := by rw [hA]; decide
      have hBound := hOverlap 2 4 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {1, 6, 7, 9, 11, 12, 13} : Finset (Fin 14)).card ≤
        slots 4 + allowance 2 {0, 8, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 6, 7, 8, 10, 11, 12} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 5 ∈ selected 2 := by rw [hA]; decide
      have hBound := hOverlap 2 5 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {2, 6, 7, 8, 10, 11, 12} : Finset (Fin 14)).card ≤
        slots 5 + allowance 2 {0, 8, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 5 = {2, 6, 7, 8, 10, 11, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 5 ∈ selected 2 := by rw [hA]; decide
      have hBound := hOverlap 2 5 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {2, 6, 7, 8, 10, 11, 13} : Finset (Fin 14)).card ≤
        slots 5 + allowance 2 {0, 8, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 6 = {3, 6, 7, 8, 9, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 6 ∈ selected 2 := by rw [hA]; decide
      have hBound := hOverlap 2 6 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {3, 6, 7, 8, 9, 12, 13} : Finset (Fin 14)).card ≤
        slots 6 + allowance 2 {0, 8, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : selected 7 = {3, 6, 7, 8, 9, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 7 ∈ selected 2 := by rw [hA]; decide
      have hBound := hOverlap 2 7 hm
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {3, 6, 7, 8, 9, 12, 13} : Finset (Fin 14)).card ≤
        slots 7 + allowance 2 {0, 8, 9, 10, 11, 12, 13})) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {0, 1, 5, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {3, 4, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ low := by rw [hB]; decide
      apply hNoSingleton 0 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {0, 1, 5, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {3, 4, 7, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ low := by rw [hB]; decide
      apply hNoSingleton 0 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {0, 1, 5, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {3, 4, 6, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ low := by rw [hB]; decide
      apply hNoSingleton 0 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 0 = {0, 1, 5, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 3, 4, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 0 ∈ low := by rw [hB]; decide
      apply hNoSingleton 0 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 7, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 7, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 7, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 7, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {3, 4, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {3, 4, 7, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {3, 4, 6, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {3, 4, 6, 7, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 1 ∈ low := by rw [hB]; decide
      apply hNoSingleton 1 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 1 = {0, 2, 5, 8, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 4, 8, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 1
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 2, 5, 8, 10, 11, 12, 13} ∩ {0, 4, 8, 10, 11} : Finset (Fin 14)).card ≤
        allowance 1 {0, 2, 5, 8, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 8, 10, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8, 9, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 8, 9, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8, 9, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 8, 9, 10} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 8, 9, 10, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 7, 8, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 7, 8, 10, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 7, 8, 9, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 7, 8, 9, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 7, 8, 9, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 7, 8, 9, 10} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 8, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 6, 8, 10, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 8, 9, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 6, 8, 9, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 8, 9, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {4, 6, 8, 9, 10} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 4, 8, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {0, 4, 8, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 4, 8, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {0, 4, 8, 10} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 4, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {0, 4, 8, 9} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 4, 8, 9, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {0, 4, 8, 9, 11} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 4, 8, 9, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {0, 4, 8, 9, 10} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 2 = {0, 8, 9, 10, 11, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 3, 4, 8, 9} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 2
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({0, 8, 9, 10, 11, 12, 13} ∩ {0, 3, 4, 8, 9} : Finset (Fin 14)).card ≤
        allowance 2 {0, 8, 9, 10, 11, 12, 13} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 7, 8, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 4
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {4, 7, 8, 11} : Finset (Fin 14)).card ≤
        allowance 4 {1, 4, 6, 7, 9, 10, 11} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 7, 8, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 4
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {4, 7, 8, 10} : Finset (Fin 14)).card ≤
        allowance 4 {1, 4, 6, 7, 9, 10, 11} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 8, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 4
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {4, 6, 8, 11} : Finset (Fin 14)).card ≤
        allowance 4 {1, 4, 6, 7, 9, 10, 11} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 8, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 4
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {4, 6, 8, 10} : Finset (Fin 14)).card ≤
        allowance 4 {1, 4, 6, 7, 9, 10, 11} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 7, 8, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 4
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {4, 6, 7, 8, 11} : Finset (Fin 14)).card ≤
        allowance 4 {1, 4, 6, 7, 9, 10, 11} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 6, 7, 8, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hBound := hLowFits 4
      rw [hA, hB] at hBound
      exact (by decide : ¬ (({1, 4, 6, 7, 9, 10, 11} ∩ {4, 6, 7, 8, 10} : Finset (Fin 14)).card ≤
        allowance 4 {1, 4, 6, 7, 9, 10, 11} + 2)) hBound
    · apply false_or_false
      intro ha hb
      have hA : selected 4 = {1, 4, 6, 7, 9, 10, 11} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {0, 4, 8} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 4 ∈ low := by rw [hB]; decide
      apply hNoSingleton 4 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 6 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8, 10} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 6 ∈ low := by rw [hB]; decide
      apply hNoSingleton 6 hm
      rw [hA, hB]
      decide
    · apply false_or_false
      intro ha hb
      have hA : selected 7 = {2, 3, 6, 7, 8, 12, 13} := by simpa only [assignment, decide_eq_true_eq] using ha
      have hB : low = {4, 8, 11} := by simpa only [assignment, decide_eq_true_eq] using hb
      have hm : source 7 ∈ low := by rw [hB]; decide
      apply hNoSingleton 7 hm
      rw [hA, hB]
      decide

/-- The concrete eight-mark projection is impossible: actual support and low
sets produce the certified CNF assignment, which the resolution theorem refutes. -/
theorem no_compatible_terminal_family
    (selected : Fin 8 → Finset (Fin 14)) (low : Finset (Fin 14))
    (hTerminal : ∀ i, Terminal i (selected i)) (hLow : LowMask low)
    (hOverlap : ∀ i j, source j ∈ selected i →
      (selected i ∩ selected j).card ≤ slots j + allowance i (selected i))
    (hLowFits : ∀ i, (selected i ∩ low).card ≤ allowance i (selected i) + 2)
    (hNoSingleton : ∀ i, source i ∈ low → (selected i ∩ low).card ≠ 1) : False :=
  eight_mark_coverage_core_excluded ⟨assignment selected low,
    assignment_satisfies selected low hTerminal hLow hOverlap hLowFits hNoSingleton⟩

end Erdos151.Order67.EightMarkBridge
