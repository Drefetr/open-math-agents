import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

/-! Small support tables for the four vertices of the forced diamond. -/
namespace Erdos151.Order67

open Finset

def elevenDiamondFourEdges : Finset (Fin 4 × Fin 4) :=
  {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

def elevenDiamondFourCovers (S : Finset (Fin 4)) (p : Fin 4 × Fin 4) : Prop :=
  p.1 ∈ S ∧ p.2 ∈ S

instance (S : Finset (Fin 4)) : DecidablePred (elevenDiamondFourCovers S) := by
  intro p
  unfold elevenDiamondFourCovers
  infer_instance

def elevenDiamondFourTriangleFree (S : Finset (Fin 4)) : Prop :=
  ¬ (({0, 2, 3} : Finset (Fin 4)) ⊆ S) ∧ ¬ (({1, 2, 3} : Finset (Fin 4)) ⊆ S)

instance (S : Finset (Fin 4)) : Decidable (elevenDiamondFourTriangleFree S) := by
  unfold elevenDiamondFourTriangleFree
  infer_instance

set_option maxHeartbeats 0 in
/-- Three triangle-free supports covering the diamond are its two wings
and central edge, in some order. -/
theorem eleven_diamond_three_support_table :
    ∀ A B C : Finset (Fin 4), elevenDiamondFourTriangleFree A →
      elevenDiamondFourTriangleFree B → elevenDiamondFourTriangleFree C →
      (∀ p ∈ elevenDiamondFourEdges,
        elevenDiamondFourCovers A p ∨ elevenDiamondFourCovers B p ∨ elevenDiamondFourCovers C p) →
      (A = {0, 1, 2} ∧ B = {0, 1, 3} ∧ C = {2, 3}) ∨
      (A = {0, 1, 2} ∧ B = {2, 3} ∧ C = {0, 1, 3}) ∨
      (A = {0, 1, 3} ∧ B = {0, 1, 2} ∧ C = {2, 3}) ∨
      (A = {0, 1, 3} ∧ B = {2, 3} ∧ C = {0, 1, 2}) ∨
      (A = {2, 3} ∧ B = {0, 1, 2} ∧ C = {0, 1, 3}) ∨
      (A = {2, 3} ∧ B = {0, 1, 3} ∧ C = {0, 1, 2}) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- If an edge without a one-private support needs both two-private
supports, the two one-private supports are the wings and both remaining
supports are the central edge. -/
theorem eleven_diamond_two_double_support_table :
    ∀ C D : Finset (Fin 4), C.card ≤ 2 → D.card ≤ 2 →
      ∀ A B : Finset (Fin 4), elevenDiamondFourTriangleFree A → elevenDiamondFourTriangleFree B →
      (∀ p ∈ elevenDiamondFourEdges,
        elevenDiamondFourCovers A p ∨ elevenDiamondFourCovers B p ∨
          (elevenDiamondFourCovers C p ∧ elevenDiamondFourCovers D p)) →
      (A = {0, 1, 2} ∧ B = {0, 1, 3} ∧ C = {2, 3} ∧ D = {2, 3}) ∨
      (A = {0, 1, 3} ∧ B = {0, 1, 2} ∧ C = {2, 3} ∧ D = {2, 3}) := by
  decide +kernel

def elevenDiamondGoodWing (S : Finset (Fin 4)) : Prop :=
  0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S

def elevenDiamondNoWingEdge (S : Finset (Fin 4)) : Prop :=
  ¬ elevenDiamondFourCovers S (0, 2) ∧ ¬ elevenDiamondFourCovers S (1, 2)

theorem eleven_diamond_three_good_wing
    (A B C : Finset (Fin 4)) (hA : elevenDiamondFourTriangleFree A)
    (hB : elevenDiamondFourTriangleFree B) (hC : elevenDiamondFourTriangleFree C)
    (hCover : ∀ p ∈ elevenDiamondFourEdges,
      elevenDiamondFourCovers A p ∨ elevenDiamondFourCovers B p ∨ elevenDiamondFourCovers C p) :
    (elevenDiamondGoodWing A ∧ elevenDiamondNoWingEdge B ∧ elevenDiamondNoWingEdge C) ∨
    (elevenDiamondGoodWing B ∧ elevenDiamondNoWingEdge A ∧ elevenDiamondNoWingEdge C) ∨
    (elevenDiamondGoodWing C ∧ elevenDiamondNoWingEdge A ∧ elevenDiamondNoWingEdge B) := by
  have h := eleven_diamond_three_support_table A B C hA hB hC hCover
  rcases h with h | h | h | h | h | h <;>
    simp_all [elevenDiamondGoodWing, elevenDiamondNoWingEdge, elevenDiamondFourCovers]

theorem eleven_diamond_two_double_good_wing
    (A B C D : Finset (Fin 4)) (hC : C.card ≤ 2) (hD : D.card ≤ 2)
    (hA : elevenDiamondFourTriangleFree A) (hB : elevenDiamondFourTriangleFree B)
    (hCover : ∀ p ∈ elevenDiamondFourEdges,
      elevenDiamondFourCovers A p ∨ elevenDiamondFourCovers B p ∨
        (elevenDiamondFourCovers C p ∧ elevenDiamondFourCovers D p)) :
    (elevenDiamondGoodWing A ∧ elevenDiamondNoWingEdge B ∧
      elevenDiamondNoWingEdge C ∧ elevenDiamondNoWingEdge D) ∨
    (elevenDiamondGoodWing B ∧ elevenDiamondNoWingEdge A ∧
      elevenDiamondNoWingEdge C ∧ elevenDiamondNoWingEdge D) := by
  have h := eleven_diamond_two_double_support_table C D hC hD A B hA hB hCover
  rcases h with h | h <;>
    simp_all [elevenDiamondGoodWing, elevenDiamondNoWingEdge, elevenDiamondFourCovers]

end Erdos151.Order67
