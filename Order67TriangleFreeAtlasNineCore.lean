import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasNineLevel9

/-! The interfaces for the order-nine atlas parent and representative graphs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

def atlasGraphAtNine (i : Fin 1897) : SimpleGraph (Fin 9) :=
  atlasGraphOfRows (atlasLevel9Rows[i.val]?.getD #[])

def atlasNineReps : List (SimpleGraph (Fin 9)) :=
  (List.finRange 1897).map atlasGraphAtNine

def atlasNineParentRows (parent : Nat) : Array Nat :=
  atlasLevel8Rows[parent]?.getD #[]

end Erdos151.Order67
