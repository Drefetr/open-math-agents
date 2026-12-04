import Mathlib.Tactic.FinCases
import Order67DegreeFiveRootedAmbient
import Order67RootCoverageAmbient
import Order67RootCoverageGroup306
import Order67SpokeRawCuts
import Std.Tactic.BVDecide.LRAT.Parser

/-! The physical graph, exact coverage formula, and raw cut replay at topology 306. -/
namespace Erdos151.Order67.RootCoverageGroup306

open Finset SimpleGraph Std.Tactic.BVDecide.LRAT
open RootCoverageCircuit (Old Outside Vertex Rows)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors)

def allRawCutsCheck : Bool :=
  (List.finRange 59).all fun r => spokeRawCutsCheck (group306RawLabel r) (group306RawCuts r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem raw_caps_match (r : Fin 59) : ∀ i : Vertex,
    zeroMarkDegreeFiveSpokeCap ((group306RawLabel r).neighbors i).card = (group306RawLabel r).spokes i := by
  fin_cases r <;> decide +kernel

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
variable {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}

/-- An ambient graph with this outside topology and an actual local XII is
excluded by a refutation of the exact coverage formula and the raw cuts. -/
theorem no_sorted_ambient_of_unsat
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12)
    (hUnsat : formula306.Unsat) (hRaw : allRawCutsCheck = true) : False := by
  obtain ⟨r, _, spokes', hAmbient, hBounds, _⟩ :=
    RootCoverageAmbient.represented_ambient outside h bounds hSorted hRoot hInd hLocal hSize
      (representative := representativeRows) (fun hw => represented_of_formula306_unsat hw hUnsat)
  have hMasks : (degreeSixLabel outside (representativeRows r) spokes').mask = (group306RawLabel r).mask :=
    funext (representative_mask_matches r)
  have hNeighbors : (degreeSixLabel outside (representativeRows r) spokes').neighbors =
      (group306RawLabel r).neighbors := by
    funext i
    simp only [DegreeSixLabel.neighbors, hMasks]
  have hCap (i : Vertex) : spokes' i ≤ (group306RawLabel r).spokes i := by
    rw [← raw_caps_match r i, ← hNeighbors, degreeSixLabel_neighbors]
    exact hBounds.spokes_le_cap outside i
  exact spokeRawCutsCheck_sound hAmbient hMasks hCap
    (fun i => (hBounds.zeroMark i).trans (by decide)) hInd hLocal hSize (group306RawCuts r)
    (List.all_eq_true.mp hRaw r (List.mem_finRange r))

/-- A checked LRAT for the exact rooted coverage formula, together with
the checked raw cuts, excludes an actual outside graph isomorphic to 306. -/
theorem outside_impossible_of_checked_trace
    (iso : degreeFiveOutsideGraph G e ≃g outside)
    (h : DegreeSixAmbient G e (degreeFiveRootedLabel G e))
    (hDegree : ∀ i, ((degreeFiveRootedLabel G e).neighbors i).card ≤ 5)
    (hGrade : ∀ i, (degreeFiveRootedLabel G e).grade i ≤ 10)
    (hMark : ∀ i, (degreeFiveRootedLabel G e).spokes i ≤ 7)
    (hNoTD : ∀ i, (degreeFiveRootedLabel G e).grade i = 10 → (degreeFiveRootedLabel G e).spokes i ≤ 5)
    (hRoot : (degreeFiveRootedLabel G e).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12)
    (proof : Array IntAction) (hProof : check proof formula306) (hRaw : allRawCutsCheck = true) : False := by
  let B := degreeFiveOutsideGraph G e
  let R := degreeFiveCrossRows G e
  let s := fun i => bareContacts G (univ \ univ.map e) (e i)
  have hLabel : degreeSixLabel B R s = degreeFiveRootedLabel G e := rfl
  have hBounds : Bounds B R s :=
    ⟨fun i => by rw [← degreeSixLabel_neighbors B R s, hLabel]; exact hDegree i,
      hLabel.symm ▸ hGrade, hMark, hLabel.symm ▸ hNoTD⟩
  obtain ⟨_, _, _, hSorted, hAmbient, hB, _, hRoot'⟩ :=
    RootCoverageAmbient.ambient_to_sorted outside iso (hLabel.symm ▸ h) hBounds (hLabel.symm ▸ hRoot)
  exact no_sorted_ambient_of_unsat hAmbient hB hSorted hRoot' hInd hLocal hSize
    (check_sound proof formula306 hProof) hRaw

end Erdos151.Order67.RootCoverageGroup306

open Erdos151.Order67.RootCoverageGroup306 Std.Tactic.BVDecide.LRAT

#print axioms outside_impossible_of_checked_trace
#print axioms Erdos151.Order67.spokeRawCutsCheck_sound

def main (args : List String) : IO Unit := do
  match args with
  | [filename] =>
      let proof ← loadLRATProof filename
      unless check proof formula306 do
        throw (IO.userError "The verified LRAT checker rejected the coverage trace")
      unless allRawCutsCheck do
        throw (IO.userError "At least one representative failed its raw-cut replay")
      IO.println "Topology 306: accepted the coverage trace and all 59 raw-cut replays"
  | _ => throw (IO.userError "Expected the path to the coverage LRAT")
