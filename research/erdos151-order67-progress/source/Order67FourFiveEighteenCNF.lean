import Order67RootedCutCNF
import Mathlib.Data.List.Sublists

/-! The crossing formulas for the five-cycle cut at eighteen vertices and 48 edges. -/
namespace Erdos151.Order67

open Finset Std.Sat

def eighteenCutCycle : Array Nat := #[18, 5, 10, 20, 9]

def eighteenCutWidths : List (List Nat) := [[4, 2, 2, 2, 2], [3, 3, 2, 2, 2], [3, 2, 3, 2, 2]]

private def nearLabels : List (Fin 18) := (List.finRange 5).map fun i => ⟨1 + i.val, by omega⟩

private def exteriorLabels : List (Fin 18) := (List.finRange 12).map fun j => ⟨6 + j.val, by omega⟩

private def uniformAdjacency (adj : Fin 18 → Fin 18 → Bool) (want : Bool) : List (Fin 18) → Bool
  | [] => true
  | v :: rest => rest.all (fun w => adj v w == want) && uniformAdjacency adj want rest

def eighteenCutPatternGroups (far : Array Nat) : List (List (Bool × Finset (Fin 18))) :=
  let farAdj (u v : Fin 18) := residualRootAdj far (u.val - 6) (v.val - 6)
  let nearAdj (u v : Fin 18) := residualRootAdj eighteenCutCycle (u.val - 1) (v.val - 1)
  let triples := List.sublistsLen 3 exteriorLabels
  let triangles := triples.filter (uniformAdjacency farAdj true)
  let independent := triples.filter (uniformAdjacency farAdj false)
  let nearPairs := List.sublistsLen 2 nearLabels
  let farEdges := (List.sublistsLen 2 exteriorLabels).filter (uniformAdjacency farAdj true)
  (nearLabels.map fun i => triangles.map fun t => (true, (i :: t).toFinset)) ++
    (nearPairs.map fun p => if uniformAdjacency nearAdj true p then
      farEdges.map fun q => (true, (p ++ q).toFinset) else []) ++
    (nearPairs.map fun p => if uniformAdjacency nearAdj false p then
      independent.map fun t => (false, (p ++ t).toFinset) else [])

def eighteenCutPatterns (far : Array Nat) : List (Bool × Finset (Fin 18)) :=
  (eighteenCutPatternGroups far).flatten

def eighteenCutPlainParts (far : Array Nat) : List (List (CNF.Clause Nat)) :=
  let edge := rootedCutEdge (d := 5) (s := 12) eighteenCutCycle far
  (eighteenCutPatternGroups far).map fun group =>
    (projectedForbiddenClauseList edge group).map (List.map fun l => (l.1 - 1, l.2))

theorem eighteen_cut_plain_parts (far : Array Nat) :
    (zeroIndexed (projectedForbiddenClauses (rootedCutEdge (d := 5) (s := 12) eighteenCutCycle far)
      (eighteenCutPatterns far))).clauses.toList = (eighteenCutPlainParts far).flatten := by
  unfold eighteenCutPatterns eighteenCutPlainParts
  simp only [zeroIndexed, projectedForbiddenClauses, Array.toList_map]
  generalize eighteenCutPatternGroups far = groups
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    simp only [projectedForbiddenClauseList, List.flatten_cons, List.map_cons, List.filterMap_append,
      List.map_append] at ih ⊢
    rw [ih]

def eighteenCutFormula (far : Array Nat) (widths : List Nat) : CNF Nat :=
  zeroIndexed (rootedCutFormula (d := 5) (s := 12) eighteenCutCycle far widths 5 (eighteenCutPatterns far))

end Erdos151.Order67
