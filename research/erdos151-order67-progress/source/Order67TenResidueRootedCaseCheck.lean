import Order67TenResidueRootedSearch
import Order67TenResidueRootedLeafData

/-! Close a pair of atlas representatives by checking all exact-width
rooted completions. -/

namespace Erdos151.Order67.TenResidueRooted

/-- Finite obligations for all pairs of root-side atlas representatives. -/
abbrev CheckedRootPair (s d countS countN : Nat) (rowsS rowsN : Array (Array Nat))
    (goodS goodN : List Nat) : Prop :=
  ∀ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS → iN.val ∈ goodN → ∀ {masks : Nat → Nat},
    let outside := rowsS[iS.val]?.getD #[]
    let neighbors := rowsN[iN.val]?.getD #[]
    let budget := residualRootEdgeBudget s d outside neighbors 26
    ResidualRootCutModel s d outside neighbors budget masks →
      ResidualRootPairWidthBound s d neighbors masks →
      ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum = budget →
      leaf s d outside neighbors masks = true

def checkPair (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat) : Bool :=
  let budget := residualRootEdgeBudget s d outside neighbors 26
  (exactWidths s d neighbors budget).all
    (checkWidth s d outside neighbors common touching (leaf s d outside neighbors))

def inCatalogue (d : Nat) (catalogue : List (List Nat)) (masks : Nat → Nat) : Bool :=
  catalogue.contains ((List.range d).map masks)

def checkedLeaves (s d : Nat) (outside neighbors : Array Nat) (catalogue : List (List Nat)) : Bool :=
  catalogue.all fun row => leaf s d outside neighbors (fun i => row[i]?.getD 0)

theorem checkedLeaves_append (s d : Nat) (outside neighbors : Array Nat) (a b : List (List Nat)) :
    checkedLeaves s d outside neighbors (a ++ b) =
      (checkedLeaves s d outside neighbors a && checkedLeaves s d outside neighbors b) := by
  simp [checkedLeaves, List.all_append]

theorem checkWidth_of_catalogue (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (widths : List Nat) (catalogue : List (List Nat))
    (coverage : checkWidth s d outside neighbors common touching (inCatalogue d catalogue) widths = true)
    (checked : checkedLeaves s d outside neighbors catalogue = true) :
    checkWidth s d outside neighbors common touching (leaf s d outside neighbors) widths = true := by
  apply checkWidth_mono s d outside neighbors common touching widths _ coverage
  intro masks hm
  let row := (List.range d).map masks
  have hr : row ∈ catalogue := List.contains_iff_mem.mp hm
  have hEq : ∀ i < d, row[i]?.getD 0 = masks i := by
    intro i hi
    simp [row, List.getElem?_range hi]
  rw [← leaf_congr s d outside neighbors _ _ hEq]
  exact List.all_eq_true.mp checked row hr

theorem checkPair_sound {s d : Nat} {outside neighbors : Array Nat} {common touching : Nat}
    {masks : Nat → Nat}
    (model : ResidualRootCutModel s d outside neighbors (residualRootEdgeBudget s d outside neighbors 26) masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks)
    (exactCost : ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum =
      residualRootEdgeBudget s d outside neighbors 26)
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (checked : checkPair s d outside neighbors common touching = true) :
    leaf s d outside neighbors masks = true :=
  checkWidths_sound model pairWidth exactCost tables (leaf_congr s d outside neighbors)
    (List.all_eq_true.mp checked)

end Erdos151.Order67.TenResidueRooted
