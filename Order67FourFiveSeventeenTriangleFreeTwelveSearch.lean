import Order67RootedCutLargeIndependent
import Order67TriangleFreeTwelveLowAtlasData
import Order67TriangleFreeAtlasEightLevel5

/-! Finite cut constraints for a triangle-free twelve-set in a sparse order-seventeen graph. -/
namespace Erdos151.Order67

def seventeenTriangleFreeOutsideOptions (far : Array Nat) : Array (List Nat) :=
  let fours := rootedCutIndependentGroups 12 4 far
  (rootedCutMaskOptions 12).map fun masks => masks.filter fun mask =>
    fours.all fun group => group.any fun j => mask.testBit j.val

def seventeenTriangleFreeOutsideSelected (widths : List Nat) : List Nat :=
  if widths[0]?.getD 0 = 5 then [1, 0, 2, 3, 4] else [0, 1, 2, 3, 4]

def seventeenTriangleFreeOutsideSearch (far near : Array Nat) (widths : List Nat) : Bool :=
  residualRootSelectedRowsSearch (seventeenTriangleFreeOutsideOptions far) widths
    (seventeenTriangleFreeOutsideSelected widths)
    (rootedCutPackedPair near (rootedCutPackedTables 12 far))
    (rootedCutLargeIndependentCheck 5 12 near far)

def seventeenTriangleFreeOutsideBucket (far near : Array Nat) (widths : List Nat) (bucket : List Nat) : Bool :=
  residualRootSelectedRowsBucket (seventeenTriangleFreeOutsideOptions far) widths
    (seventeenTriangleFreeOutsideSelected widths)
    (rootedCutPackedPair near (rootedCutPackedTables 12 far))
    (rootedCutLargeIndependentCheck 5 12 near far) bucket

def seventeenOutsideWidths (farEdges : Nat) (nearIndex : Nat) : List (List Nat) :=
  if farEdges = 20 ∧ nearIndex = 1 then
    [[4, 4, 4, 4, 4], [5, 4, 4, 4, 4], [4, 5, 4, 4, 4], [4, 4, 5, 4, 4],
      [4, 4, 4, 5, 4], [4, 4, 4, 4, 5]]
  else [[4, 4, 4, 4, 4]]

end Erdos151.Order67
