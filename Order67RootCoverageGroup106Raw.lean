import Order67RootCoverageGroup106Geometry
import Order67SpokeRawCuts

/-! The two reusable ambient raw exits for a concrete rooted geometry. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Vertex Rows graph neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel)

def capSpokes (rows : Rows) (i : Vertex) : Nat :=
  zeroMarkDegreeFiveSpokeCap (neighbors outside rows i).card

def upperLabel (rows : Rows) : DegreeSixLabel := degreeSixLabel outside rows (capSpokes rows)

def rawExit (U : DegreeSixLabel) : Option (List Vertex) → Bool
  | none => packedGradeRawCheck U 13 10
  | some cuts => spokeRawCutsCheck U cuts

theorem rawExit_no_ambient {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12)
    (U : DegreeSixLabel) (hMask : U.mask = (upperLabel rows).mask) (hSpokes : U.spokes = capSpokes rows)
    (mode : Option (List Vertex)) (hCheck : rawExit U mode = true) : False := by
  let L := degreeSixLabel outside rows spokes
  have hMasks : L.mask = U.mask := hMask.symm
  have hCap (i : Vertex) : L.spokes i ≤ U.spokes i := by
    rw [hSpokes]
    exact bounds.spokes_le_cap outside i
  have hBound (i : Vertex) : L.spokes i ≤ 8 := (bounds.zeroMark i).trans (by decide)
  cases mode with
  | none =>
    have hAdj : U.neighbors = L.neighbors := by
      funext i
      change maskFinset (U.mask i) = maskFinset (L.mask i)
      rw [hMasks]
    have hGradeCap (i : Vertex) : L.grade i ≤ U.grade i := by
      simp only [DegreeSixLabel.grade, hAdj]
      exact Nat.add_le_add_left (hCap i) _
    exact packedGradeRawCheck_no_center h hAdj hGradeCap hBound (by decide) hCheck hRoot
  | some cuts => exact spokeRawCutsCheck_sound h hMasks hCap hBound hInd hLocal hSize cuts hCheck

end Erdos151.Order67.RootCoverageGroup106
