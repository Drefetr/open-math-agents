import Order67RootCoverageCircuit

/-! The topology-250 catalogue and its instance of the generic coverage circuit. -/

namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph Std.Sat
open scoped BigOperators

export RootCoverageCircuit (Old Outside Vertex Rows rowsOfMasks Primary primaries primary_mem number
  base number_le_base lit numberedAssignment numberedAssignment_number value_lit vertexLits oldLits
  outsideLits costLits rootRanks sortingClauses blockerPattern oldCount outsideCount spokeDeficit)

namespace Primary

export RootCoverageCircuit.Primary (one edge chosen degree hit contact deficit shortage agreement sameAbove rank)

end Primary

def outsideMask : Outside → Nat := ![28, 224, 225, 225, 225, 30, 30, 30]

def outsideEdge (i j : Outside) : Bool := (outsideMask i).testBit j.val

def outside : SimpleGraph Outside where
  Adj i j := outsideEdge i j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel outside.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

def representativeMasks : Fin 8 → Old → Nat :=
  ![![0, 4, 8, 16, 32], ![0, 4, 8, 16, 96], ![0, 4, 8, 16, 224],
    ![0, 4, 8, 32, 64], ![0, 4, 8, 32, 192], ![0, 4, 24, 32, 192],
    ![4, 8, 16, 32, 64], ![4, 8, 16, 32, 192]]

def representativeRows (r : Fin 8) : Rows := rowsOfMasks (representativeMasks r)

def graph (rows : Rows) : SimpleGraph Vertex := rootMaskFinGraph outside rows

instance (rows : Rows) : DecidableRel (graph rows).Adj :=
  inferInstanceAs (DecidableRel (rootMaskFinGraph outside rows).Adj)

def neighbors (rows : Rows) (i : Vertex) : Finset Vertex := univ.filter ((graph rows).Adj i)

@[simp] theorem circuit_neighbors (rows : Rows) (i : Vertex) :
    RootCoverageCircuit.neighbors outside rows i = neighbors rows i := by
  unfold RootCoverageCircuit.neighbors neighbors RootCoverageCircuit.graph graph
  exact @Finset.filter_congr_decidable Vertex _ _ _ _

abbrev edgeLit := RootCoverageCircuit.edgeLit outside

theorem edgeLit_le_base (i j : Vertex) : (edgeLit i j).1 ≤ base :=
  RootCoverageCircuit.edgeLit_le_base outside i j

abbrev gates := RootCoverageCircuit.gates outside
abbrev independenceClauses := RootCoverageCircuit.independenceClauses outside
abbrev rowClauses := RootCoverageCircuit.rowClauses outside
abbrev plainClauses := RootCoverageCircuit.plainClauses outside
abbrev requests := RootCoverageCircuit.requests outside
abbrev formula := RootCoverageCircuit.formula outside

def cost (rows : Rows) (side : Bool) (S : Finset Vertex) : Nat :=
  (∑ i ∈ S, spokeDeficit (neighbors rows i).card) +
    ∑ j ∈ (univ \ S).filter (fun i => side = false ∨ i ≠ 13), (2 - (S ∩ neighbors rows j).card)

abbrev Witnesses := RootCoverageCircuit.Witnesses outside

abbrev Blocker := RootCoverageCircuit.Blocker 8

namespace Blocker

abbrev rows (b : Blocker) : Rows := RootCoverageCircuit.Blocker.rows representativeRows b

abbrev approved (b : Blocker) : Bool := RootCoverageCircuit.Blocker.approved outside b

/-- Each approved image is isomorphic to the indicated representative. -/
theorem represents (b : Blocker) (hb : b.approved = true) :
    Nonempty (graph (representativeRows b.representative) ≃g graph b.rows) :=
  RootCoverageCircuit.Blocker.represents outside representativeRows b hb

end Blocker

/-- One checked relabeling for each of the 62 distinct sorted blocker
images used in the pilot. -/
def blockers : List Blocker := [
  ⟨0, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨0, ![0, 1, 2, 3, 4, 6, 5, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨0, ![0, 1, 2, 3, 4, 7, 5, 6], ![0, 1, 2, 3, 4]⟩,
  ⟨0, ![1, 0, 5, 6, 7, 2, 3, 4], ![0, 4, 1, 2, 3]⟩,
  ⟨0, ![1, 0, 5, 6, 7, 3, 2, 4], ![0, 4, 1, 2, 3]⟩,
  ⟨0, ![1, 0, 5, 6, 7, 4, 2, 3], ![0, 4, 1, 2, 3]⟩,
  ⟨1, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨1, ![0, 1, 2, 3, 4, 5, 7, 6], ![0, 1, 2, 3, 4]⟩,
  ⟨1, ![0, 1, 2, 3, 4, 6, 7, 5], ![0, 1, 2, 3, 4]⟩,
  ⟨1, ![1, 0, 5, 6, 7, 2, 3, 4], ![0, 4, 1, 2, 3]⟩,
  ⟨1, ![1, 0, 5, 6, 7, 2, 4, 3], ![0, 4, 1, 2, 3]⟩,
  ⟨1, ![1, 0, 5, 6, 7, 3, 4, 2], ![0, 4, 1, 2, 3]⟩,
  ⟨2, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨2, ![1, 0, 5, 6, 7, 2, 3, 4], ![0, 4, 1, 2, 3]⟩,
  ⟨3, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 2, 3, 4, 5, 7, 6], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 2, 3, 4, 6, 7, 5], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 2, 4, 3, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 2, 4, 3, 5, 7, 6], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 2, 4, 3, 6, 7, 5], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 3, 4, 2, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 3, 4, 2, 5, 7, 6], ![0, 1, 2, 3, 4]⟩,
  ⟨3, ![0, 1, 3, 4, 2, 6, 7, 5], ![0, 1, 2, 3, 4]⟩,
  ⟨4, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨4, ![0, 1, 2, 3, 4, 6, 5, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨4, ![0, 1, 2, 3, 4, 7, 5, 6], ![0, 1, 2, 4, 3]⟩,
  ⟨4, ![0, 1, 2, 4, 3, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨4, ![0, 1, 2, 4, 3, 6, 5, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨4, ![0, 1, 2, 4, 3, 7, 5, 6], ![0, 1, 2, 4, 3]⟩,
  ⟨4, ![1, 0, 5, 6, 7, 2, 3, 4], ![0, 3, 4, 1, 2]⟩,
  ⟨4, ![1, 0, 5, 7, 6, 2, 3, 4], ![0, 3, 4, 1, 2]⟩,
  ⟨4, ![1, 0, 6, 7, 5, 2, 3, 4], ![0, 3, 4, 1, 2]⟩,
  ⟨4, ![0, 1, 3, 4, 2, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨4, ![0, 1, 3, 4, 2, 6, 5, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨4, ![0, 1, 3, 4, 2, 7, 5, 6], ![0, 1, 2, 4, 3]⟩,
  ⟨4, ![1, 0, 5, 6, 7, 3, 2, 4], ![0, 3, 4, 1, 2]⟩,
  ⟨4, ![1, 0, 5, 7, 6, 3, 2, 4], ![0, 3, 4, 1, 2]⟩,
  ⟨4, ![1, 0, 6, 7, 5, 3, 2, 4], ![0, 3, 4, 1, 2]⟩,
  ⟨4, ![1, 0, 5, 6, 7, 4, 2, 3], ![0, 4, 3, 1, 2]⟩,
  ⟨4, ![1, 0, 5, 7, 6, 4, 2, 3], ![0, 4, 3, 1, 2]⟩,
  ⟨4, ![1, 0, 6, 7, 5, 4, 2, 3], ![0, 4, 3, 1, 2]⟩,
  ⟨5, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨5, ![0, 1, 2, 3, 4, 6, 5, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨5, ![0, 1, 2, 3, 4, 7, 5, 6], ![0, 1, 2, 4, 3]⟩,
  ⟨5, ![0, 1, 3, 2, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨5, ![0, 1, 3, 2, 4, 6, 5, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨5, ![0, 1, 3, 2, 4, 7, 5, 6], ![0, 1, 2, 4, 3]⟩,
  ⟨5, ![0, 1, 4, 2, 3, 5, 6, 7], ![0, 2, 1, 3, 4]⟩,
  ⟨5, ![0, 1, 4, 2, 3, 6, 5, 7], ![0, 2, 1, 3, 4]⟩,
  ⟨5, ![0, 1, 4, 2, 3, 7, 5, 6], ![0, 2, 1, 4, 3]⟩,
  ⟨6, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨6, ![0, 1, 2, 3, 4, 5, 7, 6], ![0, 1, 2, 3, 4]⟩,
  ⟨6, ![0, 1, 2, 3, 4, 6, 7, 5], ![0, 1, 2, 3, 4]⟩,
  ⟨6, ![1, 0, 5, 6, 7, 2, 3, 4], ![3, 4, 0, 1, 2]⟩,
  ⟨6, ![1, 0, 5, 6, 7, 2, 4, 3], ![3, 4, 0, 1, 2]⟩,
  ⟨6, ![1, 0, 5, 6, 7, 3, 4, 2], ![3, 4, 0, 1, 2]⟩,
  ⟨7, ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨7, ![0, 1, 2, 3, 4, 6, 5, 7], ![0, 1, 2, 3, 4]⟩,
  ⟨7, ![0, 1, 2, 3, 4, 7, 5, 6], ![0, 1, 2, 4, 3]⟩,
  ⟨7, ![1, 0, 5, 6, 7, 2, 3, 4], ![3, 4, 0, 1, 2]⟩,
  ⟨7, ![1, 0, 5, 6, 7, 3, 2, 4], ![3, 4, 0, 1, 2]⟩,
  ⟨7, ![1, 0, 5, 6, 7, 4, 2, 3], ![4, 3, 0, 1, 2]⟩]

theorem blockers_approved : blockers.all Blocker.approved = true := by
  decide +kernel

def catalogue : RootCoverageCircuit.Catalogue :=
  ⟨8, representativeRows, blockers⟩

theorem catalogue_approved : RootCoverageCircuit.Catalogue.approved outside catalogue = true :=
  blockers_approved

def formula250 : CNF Nat := RootCoverageCircuit.catalogueFormula outside catalogue

/-- A graph missed by the catalogue gives a model via its two support witnesses. -/
theorem formula250_sat_of_not_represented {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses rows selected rank)
    (hAbsent : ∀ r, ¬ Nonempty (graph (representativeRows r) ≃g graph rows)) :
    ∃ a : Nat → Bool, formula250.Sat a :=
  RootCoverageCircuit.catalogueFormula_sat_of_not_represented outside catalogue catalogue_approved hw hAbsent

/-- A refutation of the exact compiled formula proves coverage by the eight representatives. -/
theorem represented_of_formula250_unsat {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses rows selected rank) (hUnsat : formula250.Unsat) :
    ∃ r, Nonempty (graph (representativeRows r) ≃g graph rows) :=
  RootCoverageCircuit.represented_of_catalogueFormula_unsat outside catalogue catalogue_approved hw hUnsat

end Erdos151.Order67.RootCoverageGroup250
