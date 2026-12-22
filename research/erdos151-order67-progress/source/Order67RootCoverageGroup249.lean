import Order67RootCoverageCircuit
import Order67RootCoverageGroup249RawData
import Mathlib.Tactic.FinCases

/-! The exact rooted coverage catalogue for outside topology 249. -/

namespace Erdos151.Order67.RootCoverageGroup249

open Finset SimpleGraph Std.Sat
open RootCoverageCircuit (Old Outside Vertex Rows Catalogue Blocker rowsOfMasks)

def outsideMask : Outside → Nat := ![24, 224, 224, 225, 225, 30, 30, 30]

def outside : SimpleGraph Outside where
  Adj i j := (outsideMask i).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel outside.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

abbrev graph := RootCoverageCircuit.graph outside
abbrev neighbors := RootCoverageCircuit.neighbors outside
abbrev Witnesses := RootCoverageCircuit.Witnesses outside

/-- The representative index is the same index as in the raw-cut table. -/
def representativeRows (r : Fin 79) : Rows :=
  rowsOfMasks fun i => ((group249RawCase r).rows[i.val]?).getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The raw-cut table uses exactly the graph reconstructed by each
representative in the coverage catalogue. -/
theorem representative_mask_matches (r : Fin 79) :
    ∀ i : Vertex, rootMaskCode (neighbors (representativeRows r) i) = (group249RawLabel r).mask i := by
  fin_cases r <;> decide +kernel

theorem representative_neighbors_match (r : Fin 79) (i : Vertex) :
    (group249RawLabel r).neighbors i = neighbors (representativeRows r) i := by
  unfold DegreeSixLabel.neighbors
  rw [← representative_mask_matches r i]
  ext j
  simp

private def outsideOrders : Fin 24 → Outside → Outside := ![
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 1, 2, 3, 4, 5, 7, 6],
  ![0, 1, 2, 3, 4, 6, 5, 7],
  ![0, 1, 2, 3, 4, 6, 7, 5],
  ![0, 1, 2, 3, 4, 7, 5, 6],
  ![0, 1, 2, 3, 4, 7, 6, 5],
  ![0, 1, 2, 4, 3, 5, 6, 7],
  ![0, 1, 2, 4, 3, 5, 7, 6],
  ![0, 1, 2, 4, 3, 6, 5, 7],
  ![0, 1, 2, 4, 3, 6, 7, 5],
  ![0, 1, 2, 4, 3, 7, 5, 6],
  ![0, 1, 2, 4, 3, 7, 6, 5],
  ![0, 2, 1, 3, 4, 5, 6, 7],
  ![0, 2, 1, 3, 4, 5, 7, 6],
  ![0, 2, 1, 3, 4, 6, 5, 7],
  ![0, 2, 1, 3, 4, 6, 7, 5],
  ![0, 2, 1, 3, 4, 7, 5, 6],
  ![0, 2, 1, 3, 4, 7, 6, 5],
  ![0, 2, 1, 4, 3, 5, 6, 7],
  ![0, 2, 1, 4, 3, 5, 7, 6],
  ![0, 2, 1, 4, 3, 6, 5, 7],
  ![0, 2, 1, 4, 3, 6, 7, 5],
  ![0, 2, 1, 4, 3, 7, 5, 6],
  ![0, 2, 1, 4, 3, 7, 6, 5]]

private def oldOrders : Fin 7 → Old → Old := ![
  ![0, 1, 2, 3, 4],
  ![0, 1, 2, 4, 3],
  ![0, 1, 3, 2, 4],
  ![0, 2, 1, 3, 4],
  ![0, 2, 1, 4, 3],
  ![1, 0, 2, 3, 4],
  ![2, 0, 1, 3, 4]]

/-- The distinct sorted images given by outside-permutation and old-order
table indices, grouped by the original representative. -/
private def imageCodes : List (Fin 79 × List (Fin 24 × Fin 7)) := [
  (0, [(0, 0)]),
  (1, [(0, 0), (12, 0)]),
  (2, [(0, 0), (2, 0), (4, 0)]),
  (3, [(0, 0), (1, 0), (3, 0)]),
  (4, [(0, 0)]),
  (5, [(0, 0), (1, 0), (3, 0), (6, 0), (7, 0), (9, 0)]),
  (6, [(0, 0), (2, 0), (4, 1), (6, 0), (8, 0), (10, 1)]),
  (7, [(0, 0), (1, 0), (3, 0)]),
  (8, [(0, 0), (2, 0), (4, 1)]),
  (9, [(0, 0)]),
  (10, [(0, 0)]),
  (11, [(0, 0), (6, 0), (12, 0), (18, 0)]),
  (12, [(0, 0), (2, 0), (4, 0)]),
  (13, [(0, 0)]),
  (14, [(0, 0), (12, 0)]),
  (15, [(0, 0), (2, 0), (4, 0), (6, 0), (8, 0), (10, 0), (12, 0), (14, 0), (16, 0), (18, 0), (20, 0), (22, 0)]),
  (16, [(0, 0), (1, 0), (3, 0), (6, 0), (7, 0), (9, 0), (12, 0), (13, 0), (15, 0), (18, 0), (19, 0), (21, 0)]),
  (17, [(0, 0), (6, 0), (12, 0), (18, 0)]),
  (18, [(0, 0), (2, 0), (4, 0), (12, 0), (14, 0), (16, 0)]),
  (19, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (20, [(0, 0), (12, 0)]),
  (21, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (22, [(0, 0), (2, 0), (4, 1), (12, 0), (14, 0), (16, 1)]),
  (23, [(0, 0), (1, 0), (3, 0)]),
  (24, [(0, 0), (2, 0), (4, 0), (12, 0), (14, 0), (16, 0)]),
  (25, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (26, [(0, 0), (12, 0)]),
  (27, [(0, 0), (2, 0), (4, 0), (6, 2), (8, 2), (10, 2), (12, 0), (14, 0), (16, 0), (18, 2), (20, 2), (22, 2)]),
  (28, [(0, 0), (1, 0), (3, 0), (6, 2), (7, 2), (9, 2), (12, 0), (13, 0), (15, 0), (18, 2), (19, 2), (21, 2)]),
  (29, [(0, 0), (6, 2), (12, 0), (18, 2)]),
  (30, [(0, 0), (1, 0), (3, 0), (6, 0), (7, 0), (9, 0), (12, 0), (13, 0), (15, 0), (18, 0), (19, 0), (21, 0)]),
  (31, [(0, 0), (2, 0), (4, 1), (6, 0), (8, 0), (10, 1), (12, 0), (14, 0), (16, 1), (18, 0), (20, 0), (22, 1)]),
  (32, [(0, 0), (1, 0), (3, 0), (6, 0), (7, 0), (9, 0), (12, 0), (13, 0), (15, 0), (18, 0), (19, 0), (21, 0)]),
  (33, [(0, 0), (2, 0), (4, 1), (6, 0), (8, 0), (10, 1), (12, 0), (14, 0), (16, 1), (18, 0), (20, 0), (22, 1)]),
  (34, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (35, [(0, 0), (2, 0), (4, 1), (12, 0), (14, 0), (16, 1)]),
  (36, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (37, [(0, 0), (2, 0), (4, 1), (12, 0), (14, 0), (16, 1)]),
  (38, [(0, 0), (12, 0)]),
  (39, [(0, 0), (1, 0), (3, 0)]),
  (40, [(0, 0), (2, 0), (4, 1)]),
  (41, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0), (6, 3), (7, 3), (9, 3), (18, 3), (19, 3), (21, 3)]),
  (42, [(0, 0), (2, 0), (4, 1), (12, 0), (14, 0), (16, 1), (6, 3), (8, 3), (10, 4), (18, 3), (20, 3), (22, 4)]),
  (43, [(0, 0), (6, 0)]),
  (44, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (45, [(0, 0), (2, 0), (4, 1), (12, 0), (14, 0), (16, 1)]),
  (46, [(0, 0), (12, 0), (6, 0), (18, 0)]),
  (47, [(0, 0)]),
  (48, [(0, 0), (12, 0)]),
  (49, [(0, 0)]),
  (50, [(0, 0), (6, 0), (12, 0), (18, 0)]),
  (51, [(0, 0), (2, 0), (4, 0)]),
  (52, [(0, 0)]),
  (53, [(0, 0), (2, 0), (4, 0), (6, 0), (8, 0), (10, 0), (12, 0), (14, 0), (16, 0), (18, 0), (20, 0), (22, 0)]),
  (54, [(0, 0), (1, 0), (3, 0)]),
  (55, [(0, 0)]),
  (56, [(0, 0), (2, 0), (4, 0)]),
  (57, [(0, 0), (1, 0), (3, 0), (12, 6), (13, 6), (15, 6)]),
  (58, [(0, 0), (2, 0), (4, 0), (12, 0), (14, 0), (16, 0)]),
  (59, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (60, [(0, 0), (12, 0)]),
  (61, [(0, 0), (1, 0), (3, 0), (6, 0), (7, 0), (9, 0), (12, 0), (13, 0), (15, 0), (18, 0), (19, 0), (21, 0)]),
  (62, [(0, 0), (2, 0), (4, 1), (6, 0), (8, 0), (10, 1), (12, 0), (14, 0), (16, 1), (18, 0), (20, 0), (22, 1)]),
  (63, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (64, [(0, 0), (2, 0), (4, 1), (12, 0), (14, 0), (16, 1)]),
  (65, [(0, 0), (12, 0)]),
  (66, [(0, 0), (1, 0), (3, 0), (6, 0), (7, 0), (9, 0)]),
  (67, [(0, 0), (1, 0), (3, 0), (12, 0), (13, 0), (15, 0)]),
  (68, [(0, 0), (2, 0), (4, 1), (12, 0), (14, 0), (16, 1)]),
  (69, [(0, 0), (1, 0), (3, 0), (6, 3), (7, 3), (9, 3), (12, 0), (13, 0), (15, 0), (18, 3), (19, 3), (21, 3)]),
  (70, [(0, 0), (2, 0), (4, 1), (6, 3), (8, 3), (10, 4), (12, 0), (14, 0), (16, 1), (18, 3), (20, 3), (22, 4)]),
  (71, [(0, 0), (6, 0), (12, 0), (18, 0)]),
  (72, [(0, 0), (6, 0), (12, 0), (18, 0)]),
  (73, [(0, 0), (12, 0)]),
  (74, [(0, 0), (12, 0)]),
  (75, [(0, 0), (1, 0), (3, 0)]),
  (76, [(0, 0)]),
  (77, [(0, 0), (12, 0), (6, 5), (18, 5)]),
  (78, [(0, 0), (12, 0)])]

def blockers : List (Blocker 79) :=
  imageCodes.flatMap fun ⟨r, images⟩ =>
    images.map fun ⟨q, p⟩ => ⟨r, outsideOrders q, oldOrders p⟩

def catalogue : Catalogue := ⟨79, representativeRows, blockers⟩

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

theorem blockers_count : blockers.length = 414 := by decide +kernel

def formula249 : CNF Nat := RootCoverageCircuit.catalogueFormula outside catalogue

/-- A refutation of the emitted formula transports a surviving geometry to
one of the 79 raw-case indices. -/
theorem represented_of_formula249_unsat {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses rows selected rank) (hUnsat : formula249.Unsat) :
    ∃ r, Nonempty (graph (representativeRows r) ≃g graph rows) :=
  RootCoverageCircuit.represented_of_catalogueFormula_unsat outside catalogue catalogue_approved hw hUnsat

end Erdos151.Order67.RootCoverageGroup249
