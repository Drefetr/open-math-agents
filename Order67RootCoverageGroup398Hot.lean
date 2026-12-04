import Order67RootCoverageGroup398Actual

/-! A grade-nine old singleton requires a mixed triple of total grade at
least twenty-nine. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors degreeSixLabel_grade)

theorem singleton_hot_triple {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {x : Old}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hG : SingletonGeometry rows) (hSingle : (rows x).card = 1) (hSeven : spokes (oldVertex x) = 7) :
    let L := degreeSixLabel outside rows spokes
    29 ≤ L.grade (outsideVertex 0) + L.grade (outsideVertex 5) + L.grade (outsideVertex 6) := by
  let L := degreeSixLabel outside rows spokes
  have hd : (L.neighbors (oldVertex x)).card = 2 := by
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex x)).card = 2
    rw [degreeSixLabel_neighbors, degree_old, hSingle]
  have h9 : L.grade (oldVertex x) = 9 := by
    change (L.neighbors (oldVertex x)).card + spokes (oldVertex x) = 9
    rw [hd, hSeven]
  obtain ⟨S', m, _, _, _, hCandidate⟩ :=
    degreeSix_exists_terminal h (oldVertex x) h9 hd (fun i => (bounds.zeroMark i).trans (by decide))
  let S := highLabels e S'
  obtain ⟨_, hRoot, hOut, hWidth, _, hGrade⟩ := singleton_terminal_is_mixed bounds hG hSingle hCandidate
  change rootVertex ∈ S at hRoot
  change outsideSelected S = {0, 5, 6} at hOut
  change S.card = 4 at hWidth
  change (∑ v ∈ S, L.grade v) = 39 at hGrade
  have hCount := selected_card S
  rw [if_pos hRoot, hOut, show ({0, 5, 6} : Finset Outside).card = 3 by decide, hWidth] at hCount
  have hEmpty : oldSelected S = ∅ := card_eq_zero.mp (by omega)
  have hSum := sum_selected S L.grade
  have hDistinct : (0 : Outside) ∉ ({5, 6} : Finset Outside) := by decide
  have hDistinct' : (5 : Outside) ∉ ({6} : Finset Outside) := by decide
  rw [if_pos hRoot, hEmpty, sum_empty, add_zero, hOut, sum_insert hDistinct, sum_insert hDistinct',
    sum_singleton, hGrade] at hSum
  have hTop : L.grade rootVertex ≤ 10 := bounds.grade rootVertex
  change 29 ≤ L.grade (outsideVertex 0) + L.grade (outsideVertex 5) + L.grade (outsideVertex 6)
  omega

theorem hot_triple_two_active {rows : Rows} {spokes : Vertex → Nat} (bounds : Bounds outside rows spokes)
    (hTriple : let L := degreeSixLabel outside rows spokes
      29 ≤ L.grade (outsideVertex 0) + L.grade (outsideVertex 5) + L.grade (outsideVertex 6)) :
    let t := fun j : Outside => 5 ≤ (neighbors outside rows (outsideVertex j)).card
    (t 0 ∧ (t 5 ∨ t 6)) ∨ (t 5 ∧ t 6) := by
  let L := degreeSixLabel outside rows spokes
  have hCap (j : Outside) (hCold : (neighbors outside rows (outsideVertex j)).card < 5) :
      L.grade (outsideVertex j) ≤ 9 := by
    by_contra! h10
    have hb : L.grade (outsideVertex j) ≤ 10 := bounds.grade (outsideVertex j)
    have he : L.grade (outsideVertex j) = 10 := by omega
    have hs := bounds.noTD (outsideVertex j) he
    change (degreeSixLabel outside rows spokes).grade (outsideVertex j) = 10 at he
    rw [degreeSixLabel_grade] at he
    omega
  change 29 ≤ L.grade (outsideVertex 0) + L.grade (outsideVertex 5) + L.grade (outsideVertex 6) at hTriple
  have h0 : L.grade (outsideVertex 0) ≤ 10 := bounds.grade _
  have h5 : L.grade (outsideVertex 5) ≤ 10 := bounds.grade _
  have h6 : L.grade (outsideVertex 6) ≤ 10 := bounds.grade _
  by_cases t0 : 5 ≤ (neighbors outside rows (outsideVertex 0)).card
  · left
    refine ⟨t0, ?_⟩
    by_contra! ht
    have := hCap _ ht.1
    have := hCap _ ht.2
    omega
  · right
    refine ⟨?_, ?_⟩
    · by_contra! ht
      have := hCap 0 (Nat.lt_of_not_ge t0)
      have := hCap _ ht
      omega
    · by_contra! ht
      have := hCap 0 (Nat.lt_of_not_ge t0)
      have := hCap _ ht
      omega

end Erdos151.Order67.RootCoverageGroup398
