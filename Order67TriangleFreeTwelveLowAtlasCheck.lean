import Order67RootedCutLargeIndependent
import Order67TriangleFreeAtlasEightLevel8
import Mathlib.Tactic.FinCases

/-! A finite check of rooted cuts for the low-edge twelve-vertex `(3,5)` atlas. -/
namespace Erdos151.Order67

def triangleFreeTwelveRootRowOptions (far : Array Nat) : List Nat :=
  let table := rootedCutPackedTables 8 far
  (rootedCutWidthMasks 8 2 ++ rootedCutWidthMasks 8 3).filter table.common.testBit

def triangleFreeTwelveRootColumns (outside : Array Nat) (masks : Fin 3 → Nat) : Bool :=
  (List.range 8).all fun j =>
    let cross := ((List.finRange 3).filter fun i => (masks i).testBit j).length
    let degree := ((List.range 8).filter (residualRootOutsideAdj outside j)).length + cross
    decide (3 ≤ degree ∧ degree ≤ 4)

def triangleFreeTwelveRootLeaf (far outside : Array Nat) (budget : Nat) (masks : Fin 3 → Nat) : Bool :=
  decide (((List.finRange 3).map fun i => residualRootMaskCard 8 (masks i)).sum ≤ budget) &&
    triangleFreeTwelveRootColumns outside masks &&
    (rootedCutIndependentGroups 8 2 far).all (fun group => group.any fun j =>
      (masks 0).testBit j.val || (masks 1).testBit j.val || (masks 2).testBit j.val)

/-- Test all rooted cuts, pruning each pair as soon as its masks are chosen. -/
private def twelveRootMaskTriple (a b c : Nat) : Fin 3 → Nat :=
  Fin.cases a (Fin.cases b (fun _ => c))

def triangleFreeTwelveRootRowsCovered (far outside : Array Nat) (budget : Nat) (rows : List (List Nat)) : Bool :=
  let options := triangleFreeTwelveRootRowOptions far
  let touching := (rootedCutPackedTables 8 far).touching
  options.all fun a => options.all fun b =>
    !touching.testBit (a ||| b) || options.all fun c =>
      !(touching.testBit (a ||| c) && touching.testBit (b ||| c) &&
        triangleFreeTwelveRootLeaf far outside budget (twelveRootMaskTriple a b c)) || rows.contains [a, b, c]

theorem triangle_free_twelve_root_mask_key_covered {far outside : Array Nat} {budget : Nat} {rows : List (List Nat)}
    {masks : Fin 3 → Nat}
    (hRows : ∀ i, masks i ∈ triangleFreeTwelveRootRowOptions far)
    (hPair : ∀ i j : Fin 3, i < j →
      (rootedCutPackedTables 8 far).touching.testBit (masks i ||| masks j) = true)
    (hLeaf : triangleFreeTwelveRootLeaf far outside budget masks = true)
    (hChecked : triangleFreeTwelveRootRowsCovered far outside budget rows = true) :
    [masks 0, masks 1, masks 2] ∈ rows := by
  have hA := List.all_eq_true.mp hChecked (masks 0) (hRows 0)
  have hB := List.all_eq_true.mp hA (masks 1) (hRows 1)
  simp only [hPair 0 1 (by decide), Bool.not_true, Bool.false_or] at hB
  have hC := List.all_eq_true.mp hB (masks 2) (hRows 2)
  have hm : twelveRootMaskTriple (masks 0) (masks 1) (masks 2) = masks := by
    funext i
    fin_cases i <;> rfl
  simp only [hPair 0 2 (by decide), hPair 1 2 (by decide), hm, hLeaf,
    Bool.true_and, Bool.not_true, Bool.false_or] at hC
  exact List.contains_iff_mem.mp hC

end Erdos151.Order67
