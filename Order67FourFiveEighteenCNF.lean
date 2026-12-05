import Order67RootedCutCNF
import Mathlib.Data.List.Sublists

/-! The crossing formulas for the five-cycle cut at eighteen vertices and 48 edges. -/
namespace Erdos151.Order67

open Finset Std.Sat

def eighteenCutCycle : Array Nat := #[18, 5, 10, 20, 9]

def eighteenCutWidths : List (List Nat) := [[4, 2, 2, 2, 2], [3, 3, 2, 2, 2], [3, 2, 3, 2, 2]]

private def nearLabels : List (Fin 18) := (List.finRange 5).map fun i => ⟨1 + i.val, by omega⟩

private def exteriorLabels : List (Fin 18) := (List.finRange 12).map fun j => ⟨6 + j.val, by omega⟩

def eighteenCutPatterns : List (Bool × Finset (Fin 18)) :=
  let triples := List.sublistsLen 3 exteriorLabels
  let nearPairs := List.sublistsLen 2 nearLabels
  let farPairs := List.sublistsLen 2 exteriorLabels
  (nearLabels.flatMap fun i => triples.map fun t => (true, (i :: t).toFinset)) ++
    (nearPairs.flatMap fun p => farPairs.map fun q => (true, (p ++ q).toFinset)) ++
    (nearPairs.flatMap fun p => triples.map fun t => (false, (p ++ t).toFinset))

def eighteenCutFormula (far : Array Nat) (widths : List Nat) : CNF Nat :=
  zeroIndexed (rootedCutFormula (d := 5) (s := 12) eighteenCutCycle far widths 5 eighteenCutPatterns)

end Erdos151.Order67
