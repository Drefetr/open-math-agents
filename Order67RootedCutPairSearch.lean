import Order67ResidualRootCut

/-! Numeric row and pair search for rooted cuts in `(4,5)` graphs. -/

namespace Erdos151.Order67

/-- Bit `m` records whether column `j` belongs to the exterior mask `m`. -/
def rootedCutBitColumn : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, j =>
      if s = j then (2 ^ (2 ^ s) - 1) <<< (2 ^ s)
      else let c := rootedCutBitColumn s j; c ||| (c <<< (2 ^ s))

def rootedCutFullTable (s : Nat) : Nat := 2 ^ (2 ^ s) - 1

/-- The exterior triangles which a single row cannot contain. -/
def rootedCutFarTriangles (s : Nat) (far : Array Nat) : List (Nat × Nat × Nat) :=
  (residualRootTriples s).filter fun (a, b, c) =>
    residualRootAdj far a b && residualRootAdj far a c && residualRootAdj far b c

/-- The exterior edges which cannot occur in the common neighbors of an adjacent pair. -/
def rootedCutFarEdges (s : Nat) (far : Array Nat) : List (Nat × Nat) :=
  (residualRootPairs s).filter fun (a, b) => residualRootAdj far a b

/-- The independent exterior triples which the union of a nonadjacent pair's rows must hit. -/
def rootedCutFarIndependentTriples (s : Nat) (far : Array Nat) : List (Nat × Nat × Nat) :=
  (residualRootTriples s).filter fun (a, b, c) =>
    !residualRootAdj far a b && !residualRootAdj far a c && !residualRootAdj far b c

/-- The acceptance bits for single rows, adjacent pairs, and nonadjacent pairs. -/
structure RootedCutPackedTables where
  row : Nat
  common : Nat
  touching : Nat
  deriving DecidableEq

def rootedCutPackedTables (s : Nat) (far : Array Nat) : RootedCutPackedTables :=
  let v := rootedCutBitColumn s
  let full := rootedCutFullTable s
  ⟨((rootedCutFarTriangles s far).map fun (a, b, c) => full ^^^ (v a &&& v b &&& v c)).foldr (· &&& ·) full,
   ((rootedCutFarEdges s far).map fun (a, b) => full ^^^ (v a &&& v b)).foldr (· &&& ·) full,
   ((rootedCutFarIndependentTriples s far).map fun (a, b, c) => v a ||| v b ||| v c).foldr (· &&& ·) full⟩

/-- Enumerate masks of one width by appending a bit of weight `2^s`. -/
def rootedCutWidthMasks : Nat → Nat → List Nat
  | 0, w => if w = 0 then [0] else []
  | s + 1, w =>
      if s + 1 < w then []
      else rootedCutWidthMasks s w ++
        (if w = 0 then [] else (rootedCutWidthMasks s (w - 1)).map (fun m => 2 ^ s + m))

/-- Enumerate masks grouped by width before imposing the row test. -/
def rootedCutMaskOptions (s : Nat) : Array (List Nat) :=
  (List.range (s + 1)).toArray.map (rootedCutWidthMasks s)

/-- Filter candidates by the single-row test. -/
def rootedCutPackedOptions (tables : RootedCutPackedTables) (masks : Array (List Nat)) : Array (List Nat) :=
  masks.map fun group => group.filter tables.row.testBit

/-- The pair predicate used by the selected-width search. -/
def rootedCutPackedPair (near : Array Nat) (tables : RootedCutPackedTables) (i j m n : Nat) : Bool :=
  if residualRootAdj near i j then tables.common.testBit (m &&& n)
  else tables.touching.testBit (m ||| n)

/-- The computed selected-width check, with an optional final predicate. -/
def rootedCutPairSearch (s : Nat) (near far : Array Nat) (widths selected : List Nat)
    (accept : (Nat → Nat) → Bool) : Bool :=
  let tables := rootedCutPackedTables s far
  let options := rootedCutPackedOptions tables (rootedCutMaskOptions s)
  residualRootSelectedRowsSearch options widths selected (rootedCutPackedPair near tables) accept

end Erdos151.Order67
