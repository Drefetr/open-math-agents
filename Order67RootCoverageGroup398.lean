import Order67RootCoverageGroup398Geometry
import Order67RootCoverageGroup398Residue
import Order67RootCoverageGroup398WeakPair

/-! Ambient transport for the final observed topology-398 geometry. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors rowsOfMasks)
open RootCoverageAmbient (Bounds degreeSixLabel)

def residueRows : Rows := rowsOfMasks ![1, 1, 1, 1, 32]

theorem residue_rows_mask_matches : ∀ i : Vertex,
    rootMaskCode (neighbors outside residueRows i) = residueMask i := by decide +kernel

/-- No ambient rooted graph can realize the residue up to an isomorphism
fixing the distinguished grade-ten root. -/
theorem no_ambient_of_residue_iso
    {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat}
    (f : graph outside residueRows ≃g graph outside rows) (hFix : f 13 = 13)
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10) : False := by
  obtain ⟨hRep, hBounds, _⟩ := RootCoverageAmbient.ambient_along_iso outside f h bounds
  have hRepRoot : (degreeSixLabel outside residueRows (spokes ∘ f)).grade 13 = 10 := by
    rw [← hRep.labelGrade]
    change bareDegree G (e (f 13)) = 10
    rw [hFix, h.labelGrade]
    exact hRoot
  exact no_residue_ambient hRep (funext residue_rows_mask_matches)
    hBounds.grade hBounds.zeroMark hBounds.noTD hRepRoot

def weakPairRows (b : Bool) : Rows := rowsOfMasks
  (if b then ![1, 1, 1, 32, 64] else ![0, 1, 1, 32, 64])

theorem weakPair_rows_mask_matches : ∀ (b : Bool) (i : Vertex),
    rootMaskCode (neighbors outside (weakPairRows b) i) = (weakPairUpper b).mask i := by
  decide +kernel

/-- The two weak-column layouts fail for every ambient spoke label, and
this failure transports through any isomorphism fixing the root. -/
theorem no_ambient_of_weakPair_iso
    {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} (b : Bool)
    (f : graph outside (weakPairRows b) ≃g graph outside rows) (hFix : f 13 = 13)
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10) : False := by
  obtain ⟨hRep, hBounds, _⟩ := RootCoverageAmbient.ambient_along_iso outside f h bounds
  have hRepRoot : (degreeSixLabel outside (weakPairRows b) (spokes ∘ f)).grade 13 = 10 := by
    rw [← hRep.labelGrade]
    change bareDegree G (e (f 13)) = 10
    rw [hFix, h.labelGrade]
    exact hRoot
  exact no_weakPair_ambient b hRep (funext (weakPair_rows_mask_matches b))
    hBounds.grade hBounds.zeroMark hBounds.noTD hRepRoot

end Erdos151.Order67.RootCoverageGroup398
