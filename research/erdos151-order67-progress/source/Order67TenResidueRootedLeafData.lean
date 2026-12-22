import Order67ResidualRootCut
import Order67HighMaskCode

/-! Numeric leaf predicates for the tight rooted residue. -/

namespace Erdos151.Order67.TenResidueRooted

open Finset

abbrev Label (s d : Nat) := RootMaskVertex (Fin d) (Fin s)

def adj {s d : Nat} (outside neighbors : Array Nat) (masks : Nat → Nat) :
    Label s d → Label s d → Bool
  | none, some (.inl _) | some (.inl _), none => true
  | some (.inl i), some (.inl j) => residualRootAdj neighbors i.val j.val
  | some (.inr i), some (.inr j) => residualRootOutsideAdj outside i.val j.val
  | some (.inl i), some (.inr j) | some (.inr j), some (.inl i) => (masks i.val).testBit j.val
  | _, _ => false

def labeledAdj (s d : Nat) (outside neighbors : Array Nat) (masks : Nat → Nat)
    (i j : Fin (d + s + 1)) : Bool :=
  adj outside neighbors masks (rootMaskLabelEquiv d s i) (rootMaskLabelEquiv d s j)

def endpointsSlow {n : Nat} (edge : Fin n → Fin n → Bool) : Nat :=
  let vertices := List.finRange n
  (vertices.filter fun i => vertices.any fun j =>
    edge i j && !(vertices.any fun k => edge k i && edge k j)).length

private def incoming {n : Nat} (edge : Fin n → Fin n → Bool) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun k => edge k i

def endpoints {n : Nat} (edge : Fin n → Fin n → Bool) : Nat :=
  let vertices := List.finRange n
  let masks := Array.ofFn fun i : Fin n => rootMaskCode (incoming edge i)
  (vertices.filter fun i => vertices.any fun j =>
    let iMask := masks[i.val]'(by simp [masks])
    let jMask := masks[j.val]'(by simp [masks])
    edge i j && ((iMask &&& jMask) == 0)).length

theorem endpoints_eq_slow {n : Nat} (edge : Fin n → Fin n → Bool) :
    endpoints edge = endpointsSlow edge := by
  have hNo (i j : Fin n) :
      (rootMaskCode (incoming edge i) &&& rootMaskCode (incoming edge j) == 0) =
        !((List.finRange n).any fun k => edge k i && edge k j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff]
    change _ ↔ ¬ ((List.finRange n).any fun k => edge k i && edge k j) = true
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro h ⟨k, hi, hj⟩
      have hbit := congrArg (fun m : Nat => m.testBit k.val) h
      simp [Nat.testBit_and, rootMaskCode_testBit, incoming, hi, hj] at hbit
    · intro h
      apply rootMaskCode_and_eq_zero
      rw [maskFinset_rootMaskCode]
      apply Finset.disjoint_left.mpr
      intro k hi hj
      exact h ⟨k, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  simp only [endpoints, endpointsSlow, Array.getElem_ofFn]
  simp only [hNo]

def hasIndependentQuartet {s d : Nat} (neighbors : Array Nat) (masks : Nat → Nat) : Bool :=
  decide (3 ≤ d ∧ 1 ≤ s) &&
    (!(residualRootAdj neighbors 0 1) && !(residualRootAdj neighbors 0 2) &&
      !(residualRootAdj neighbors 1 2)) &&
    (!((masks 0).testBit 0) && !((masks 1).testBit 0) && !((masks 2).testBit 0))

/-- The first disjunct checks bare endpoints. The second checks the four
labels given by the first three root neighbors and first nonneighbor. -/
def leaf (s d : Nat) (outside neighbors : Array Nat) (masks : Nat → Nat) : Bool :=
  hasIndependentQuartet (s := s) (d := d) neighbors masks ||
    decide (endpoints (labeledAdj s d outside neighbors masks) ≤ 5)

private theorem adj_congr {s d : Nat} (outside neighbors : Array Nat)
    {a b : Nat → Nat} (h : ∀ i < d, a i = b i) (u v : Label s d) :
    adj outside neighbors a u v = adj outside neighbors b u v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => cases v <;> rfl
  | some u =>
    cases v with
    | none => cases u <;> rfl
    | some v =>
      cases u with
      | inl i => cases v with
        | inl j => rfl
        | inr j => simp [adj, h i.val i.isLt]
      | inr j => cases v with
        | inl i => simp [adj, h i.val i.isLt]
        | inr i => rfl

theorem leaf_congr (s d : Nat) (outside neighbors : Array Nat) (a b : Nat → Nat)
    (h : ∀ i < d, a i = b i) : leaf s d outside neighbors a = leaf s d outside neighbors b := by
  have hEdge : labeledAdj s d outside neighbors a = labeledAdj s d outside neighbors b := by
    funext i j
    exact adj_congr outside neighbors h ..
  unfold leaf
  rw [hEdge]
  by_cases hd : 3 ≤ d
  · simp [hasIndependentQuartet, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  · simp [hasIndependentQuartet, hd]

end Erdos151.Order67.TenResidueRooted
