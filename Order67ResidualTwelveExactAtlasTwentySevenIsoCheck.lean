import Order67ResidualTwelveExactAtlasTwentySevenKernelSearch

/-! Literal row and isomorphism checks without the graph-theory imports. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven

inductive CutVertex where
  | root
  | near (i : Nat)
  | far (j : Nat)

def decodeCutVertex (d i : Nat) : CutVertex :=
  if i = 0 then .root else if i ≤ d then .near (i - 1) else .far (i - (1 + d))

def cutVertexAdjacent (outside near : Array Nat) (masks : Nat → Nat) : CutVertex → CutVertex → Bool
  | .root, .near _ | .near _, .root => true
  | .near i, .near j => sideAdj near i j
  | .far i, .far j => i != j && !sideAdj outside i j
  | .near i, .far j | .far j, .near i => (masks i).testBit j
  | _, _ => false

structure IsoWitness where
  masks : List Nat
  target : Nat
  image : Array Nat

def targetIndex (images : Array Nat) (i : Nat) : Nat := images[i]?.getD 0 % 12

def isoCheck (s d : Nat) (outside near : Array Nat) (catalogue : List (Array Nat)) (w : IsoWitness) : Bool :=
  decide (1 + d + s = 12) && decide (w.target < catalogue.length) &&
    let B := catalogue[w.target]?.getD #[]
    let f := targetIndex w.image
    let masks := fun i : Nat => w.masks[i]?.getD 0
    (List.range 12).all fun i => (List.range 12).all fun j =>
      (i == j || f i != f j) &&
        decide (sideAdj B (f i) (f j) = cutVertexAdjacent outside near masks
          (decodeCutVertex d i) (decodeCutVertex d j))

theorem iso_check_of_true {s d : Nat} {outside near : Array Nat} {catalogue : List (Array Nat)}
    {w : IsoWitness} (h : isoCheck s d outside near catalogue w = true) :
    (1 + d + s = 12 ∧ w.target < catalogue.length) ∧
    ∀ i j, i < 12 → j < 12 →
      (i = j ∨ targetIndex w.image i ≠ targetIndex w.image j) ∧
        sideAdj (catalogue[w.target]?.getD #[]) (targetIndex w.image i) (targetIndex w.image j) =
          cutVertexAdjacent outside near (fun a => w.masks[a]?.getD 0)
            (decodeCutVertex d i) (decodeCutVertex d j) := by
  simp only [isoCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro i j hi hj
  have hPair := List.all_eq_true.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simpa [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] using hPair

def outsideAdjacent (rows : Array Nat) (i j : Nat) : Bool := i != j && !sideAdj rows i j

def outsideTriangles (s : Nat) (rows : Array Nat) : List (Nat × Nat × Nat) :=
  (orderedTriples s).filter fun (a, b, c) =>
    outsideAdjacent rows a b && outsideAdjacent rows a c && outsideAdjacent rows b c

def rowMaskWidth (s m : Nat) : Nat := ((List.range s).filter m.testBit).length

def widthMasks (s : Nat) (outside : Array Nat) (width : Nat) : List Nat :=
  (List.range (2^s)).filter fun m =>
    decide (rowMaskWidth s m = width) &&
      (outsideTriangles s outside).all fun (a, b, c) => !(m.testBit a && m.testBit b && m.testBit c)

def widthOptionsCheck (s : Nat) (outside : Array Nat) (options : Array (List Nat)) : Bool :=
  (List.range (s + 1)).all fun w => decide (options[w]?.getD [] = widthMasks s outside w)

end Erdos151.Order67.ResidualTwelveTwentySeven
