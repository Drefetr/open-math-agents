import Order67RootCoverageCircuit
import Order67RootCoverageGroup306RawData
import Mathlib.Tactic.FinCases

/-! The exact rooted coverage catalogue for outside topology 306. -/

namespace Erdos151.Order67.RootCoverageGroup306

open Finset SimpleGraph Std.Sat
open RootCoverageCircuit (Old Outside Vertex Rows Catalogue Blocker rowsOfMasks)

def outsideMask : Outside → Nat := ![50, 193, 56, 196, 197, 197, 58, 58]

def outside : SimpleGraph Outside where
  Adj i j := (outsideMask i).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel outside.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

abbrev graph := RootCoverageCircuit.graph outside
abbrev neighbors := RootCoverageCircuit.neighbors outside
abbrev Witnesses := RootCoverageCircuit.Witnesses outside

/-- The representative index is the same index as in the raw-cut table. -/
def representativeRows (r : Fin 59) : Rows :=
  rowsOfMasks fun i => ((group306RawCase r).rows[i.val]?).getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The raw-cut table uses exactly the graph reconstructed by each
representative in the coverage catalogue. -/
theorem representative_mask_matches (r : Fin 59) :
    ∀ i : Vertex, rootMaskCode (neighbors (representativeRows r) i) = (group306RawLabel r).mask i := by
  fin_cases r <;> decide +kernel

theorem representative_neighbors_match (r : Fin 59) (i : Vertex) :
    (group306RawLabel r).neighbors i = neighbors (representativeRows r) i := by
  unfold DegreeSixLabel.neighbors
  rw [← representative_mask_matches r i]
  ext j
  simp

private def outsideOrders : Fin 16 → Outside → Outside := ![
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 1, 2, 3, 4, 5, 7, 6],
  ![0, 1, 2, 3, 5, 4, 6, 7],
  ![0, 1, 2, 3, 5, 4, 7, 6],
  ![1, 0, 3, 2, 6, 7, 4, 5],
  ![1, 0, 3, 2, 6, 7, 5, 4],
  ![1, 0, 3, 2, 7, 6, 4, 5],
  ![1, 0, 3, 2, 7, 6, 5, 4],
  ![2, 3, 0, 1, 4, 5, 6, 7],
  ![2, 3, 0, 1, 4, 5, 7, 6],
  ![2, 3, 0, 1, 5, 4, 6, 7],
  ![2, 3, 0, 1, 5, 4, 7, 6],
  ![3, 2, 1, 0, 6, 7, 4, 5],
  ![3, 2, 1, 0, 6, 7, 5, 4],
  ![3, 2, 1, 0, 7, 6, 4, 5],
  ![3, 2, 1, 0, 7, 6, 5, 4]]

private def oldOrders : Fin 24 → Old → Old := ![
  ![0, 1, 2, 3, 4],
  ![0, 1, 2, 4, 3],
  ![0, 1, 3, 2, 4],
  ![0, 1, 3, 4, 2],
  ![0, 1, 4, 2, 3],
  ![0, 1, 4, 3, 2],
  ![0, 2, 1, 3, 4],
  ![0, 2, 1, 4, 3],
  ![0, 3, 1, 2, 4],
  ![0, 3, 4, 1, 2],
  ![0, 3, 4, 2, 1],
  ![0, 4, 3, 1, 2],
  ![0, 4, 3, 2, 1],
  ![1, 0, 2, 3, 4],
  ![1, 0, 3, 2, 4],
  ![1, 0, 4, 2, 3],
  ![1, 0, 4, 3, 2],
  ![2, 0, 1, 3, 4],
  ![2, 0, 1, 4, 3],
  ![2, 3, 0, 1, 4],
  ![3, 0, 1, 2, 4],
  ![3, 2, 0, 1, 4],
  ![3, 4, 0, 1, 2],
  ![3, 4, 2, 0, 1]]

/-- Distinct sorted images grouped by the original representative. Each pair
indexes an outside permutation and an ordering of the five old neighbors. -/
private def imageCodes : List (Fin 59 × List (Fin 16 × Fin 24)) := [
  (0, [(0, 0), (1, 0), (4, 8), (5, 8), (8, 0), (9, 0), (12, 8), (13, 8)]),
  (1, [(0, 0), (4, 0)]),
  (2, [(0, 0), (4, 0)]),
  (3, [(0, 0), (12, 6), (8, 6), (4, 0)]),
  (4, [(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (6, 1), (5, 1), (7, 1)]),
  (5, [(0, 0), (2, 0), (12, 7), (14, 7), (8, 6), (10, 6), (4, 1), (6, 1)]),
  (6, [(0, 0), (4, 1)]),
  (7, [(0, 0), (1, 0), (4, 4), (5, 4), (8, 0), (9, 0), (12, 4), (13, 4)]),
  (8, [(0, 0), (4, 4), (8, 0), (12, 4)]),
  (9, [(0, 0), (1, 0), (2, 2), (3, 2), (4, 4), (6, 5), (5, 4), (7, 5), (8, 0), (9, 0), (10, 2), (11, 2), (12, 4), (14, 5), (13, 4), (15, 5)]),
  (10, [(0, 0), (2, 2), (4, 4), (6, 5), (8, 0), (10, 2), (12, 4), (14, 5)]),
  (11, [(0, 0), (2, 0), (4, 3), (6, 3), (8, 0), (10, 0), (12, 3), (14, 3)]),
  (12, [(0, 0), (2, 0), (4, 3), (6, 3), (8, 0), (10, 0), (12, 3), (14, 3)]),
  (13, [(0, 0), (4, 3), (8, 0), (12, 3)]),
  (14, [(0, 0), (4, 3), (8, 0), (12, 3)]),
  (15, [(0, 0), (1, 0), (12, 4), (13, 4), (8, 0), (9, 0), (4, 4), (5, 4)]),
  (16, [(0, 0), (12, 4), (8, 0), (4, 4)]),
  (17, [(0, 0)]),
  (18, [(0, 0), (8, 0), (1, 1), (9, 1), (4, 9), (12, 9), (5, 11), (13, 11)]),
  (19, [(0, 0), (1, 1), (4, 9), (6, 10), (2, 6), (3, 7), (5, 11), (7, 12)]),
  (20, [(0, 0), (2, 0), (4, 19), (6, 19), (8, 0), (10, 0), (12, 19), (14, 19)]),
  (21, [(0, 0), (8, 22), (4, 17), (12, 23)]),
  (22, [(0, 0), (1, 0), (4, 17), (5, 17), (12, 21), (13, 21), (8, 20), (9, 20)]),
  (23, [(0, 0), (1, 0), (2, 0), (3, 0), (4, 18), (6, 18), (5, 18), (7, 18), (8, 0), (9, 0), (10, 0), (11, 0), (12, 18), (14, 18), (13, 18), (15, 18)]),
  (24, [(0, 0), (2, 0), (4, 0), (6, 0)]),
  (25, [(0, 0), (4, 0)]),
  (26, [(0, 0), (8, 17), (4, 0), (12, 17)]),
  (27, [(0, 0), (12, 17), (4, 0), (8, 17)]),
  (28, [(0, 0), (1, 0), (2, 0), (3, 0), (12, 18), (14, 18), (13, 18), (15, 18), (4, 1), (6, 1), (5, 1), (7, 1), (8, 17), (9, 17), (10, 17), (11, 17)]),
  (29, [(0, 0), (2, 0), (12, 18), (14, 18), (4, 1), (6, 1), (8, 17), (10, 17)]),
  (30, [(0, 0), (1, 0), (12, 18), (13, 18), (4, 1), (5, 1), (8, 17), (9, 17)]),
  (31, [(0, 0), (12, 18), (4, 1), (8, 17)]),
  (32, [(0, 0), (12, 17), (4, 0), (8, 17)]),
  (33, [(0, 0), (1, 0), (4, 4), (5, 4), (8, 0), (9, 0), (12, 4), (13, 4)]),
  (34, [(0, 0), (4, 4), (8, 0), (12, 4)]),
  (35, [(0, 0), (1, 0), (2, 2), (3, 2), (4, 4), (6, 5), (5, 4), (7, 5), (8, 0), (9, 0), (10, 2), (11, 2), (12, 4), (14, 5), (13, 4), (15, 5)]),
  (36, [(0, 0), (2, 2), (4, 4), (6, 5), (8, 0), (10, 2), (12, 4), (14, 5)]),
  (37, [(0, 0), (2, 0), (4, 3), (6, 3), (8, 0), (10, 0), (12, 3), (14, 3)]),
  (38, [(0, 0), (2, 0), (4, 3), (6, 3), (8, 0), (10, 0), (12, 3), (14, 3)]),
  (39, [(0, 0), (4, 3), (8, 0), (12, 3)]),
  (40, [(0, 0), (4, 3), (8, 0), (12, 3)]),
  (41, [(0, 0), (1, 0), (4, 4), (5, 4)]),
  (42, [(0, 0), (1, 0), (12, 15), (13, 15), (8, 13), (9, 13), (4, 4), (5, 4)]),
  (43, [(0, 0), (1, 0), (12, 15), (13, 15), (8, 13), (9, 13), (4, 4), (5, 4)]),
  (44, [(0, 0), (12, 15), (8, 13), (4, 4)]),
  (45, [(0, 0), (12, 15), (8, 13), (4, 4)]),
  (46, [(0, 0), (1, 0), (12, 15), (14, 16), (2, 2), (3, 2), (13, 15), (15, 16), (8, 13), (9, 13), (4, 4), (6, 5), (10, 14), (11, 14), (5, 4), (7, 5)]),
  (47, [(0, 0), (2, 2), (12, 15), (14, 16), (8, 13), (10, 14), (4, 4), (6, 5)]),
  (48, [(0, 0), (1, 0), (4, 4), (5, 4), (8, 0), (9, 0), (12, 4), (13, 4)]),
  (49, [(0, 0), (4, 4), (8, 0), (12, 4)]),
  (50, [(0, 0), (2, 0), (4, 3), (6, 3), (8, 0), (10, 0), (12, 3), (14, 3)]),
  (51, [(0, 0), (4, 3), (8, 0), (12, 3)]),
  (52, [(0, 0), (4, 9), (8, 0), (12, 9)]),
  (53, [(0, 0), (1, 1), (4, 9), (5, 11), (8, 0), (9, 1), (12, 9), (13, 11)]),
  (54, [(0, 0), (2, 6), (4, 9), (6, 10), (8, 0), (10, 6), (12, 9), (14, 10)]),
  (55, [(0, 0), (1, 1), (2, 6), (3, 7), (4, 9), (6, 10), (5, 11), (7, 12), (8, 0), (9, 1), (10, 6), (11, 7), (12, 9), (14, 10), (13, 11), (15, 12)]),
  (56, [(0, 0), (4, 9), (8, 0), (12, 9)]),
  (57, [(0, 0), (4, 9)]),
  (58, [(0, 0), (1, 1), (12, 9), (13, 11), (8, 0), (9, 1), (4, 9), (5, 11)])]

def blockers : List (Blocker 59) :=
  imageCodes.flatMap fun ⟨r, images⟩ =>
    images.map fun ⟨q, p⟩ => ⟨r, outsideOrders q, oldOrders p⟩

def catalogue : Catalogue := ⟨59, representativeRows, blockers⟩

private theorem outsideOrders_checked : ∀ k, (∀ i j, outsideOrders k i = outsideOrders k j → i = j) ∧
    (∀ i j, (RootCoverageCircuit.outsideEdge outside (outsideOrders k i) (outsideOrders k j)) =
      RootCoverageCircuit.outsideEdge outside i j) := by
  decide +kernel

private theorem oldOrders_checked : ∀ k i j, oldOrders k i = oldOrders k j → i = j := by
  decide +kernel

/-- Check the relabelings using the two short shared permutation tables. -/
theorem catalogue_approved : Catalogue.approved outside catalogue = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨entry, _, hEntry⟩ := List.mem_flatMap.mp hb
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hEntry
  have hOutside := outsideOrders_checked pair.1
  exact decide_eq_true ⟨hOutside.1, oldOrders_checked pair.2, hOutside.2⟩

theorem blockers_count : blockers.length = 399 := by decide +kernel

def formula306 : CNF Nat := RootCoverageCircuit.catalogueFormula outside catalogue

/-- A refutation of the emitted formula transports a surviving geometry to
one of the 59 raw-case indices. -/
theorem represented_of_formula306_unsat {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses rows selected rank) (hUnsat : formula306.Unsat) :
    ∃ r, Nonempty (graph (representativeRows r) ≃g graph rows) :=
  RootCoverageCircuit.represented_of_catalogueFormula_unsat outside catalogue catalogue_approved hw hUnsat

end Erdos151.Order67.RootCoverageGroup306
