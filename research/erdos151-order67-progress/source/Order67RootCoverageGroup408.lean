import Order67RootCoverageGroup408Root
import Order67RootCoverageGroup408Singleton
import Order67LabelledGlobalRaw

/-! Ambient composition of the topology-408 structural proof and root table. -/
namespace Erdos151.Order67.RootCoverageGroup408

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors degreeSixLabel_grade)
open scoped BigOperators

private theorem global_actual_budget {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    let S := highLabels e K
    (∑ v ∈ S, (7 - spokes v)) + ∑ v ∈ univ \ S, (2 - (S ∩ neighbors outside rows v).card) ≤ 4 := by
  let L := degreeSixLabel outside rows spokes
  let S := highLabels e K
  let C := fun j => (S ∩ neighbors outside rows j).card
  let O := (univ : Finset Vertex) \ S
  obtain ⟨hIndS, hWidth, hRaw⟩ :=
    degreeSix_global_cap_raw_budget h hInd hLocal hSize L.grade (fun _ => le_rfl)
  change (∑ v ∈ S, (7 - spokes v)) + ∑ v ∈ O, (2 - C v) ≤ 4
  have hSymm (i j : Vertex) : j ∈ neighbors outside rows i ↔ i ∈ neighbors outside rows j := by
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨fun ha => ha.symm, fun ha => ha.symm⟩
  have hCut : (∑ v ∈ S, (neighbors outside rows v).card) = ∑ v ∈ O, C v :=
    zero_mark_global_high_cut (neighbors outside rows) S hSymm
      (by simpa only [degreeSixLabel_neighbors] using hIndS)
  have hSums : (∑ v ∈ S, L.grade v) + (∑ v ∈ S, (7 - spokes v)) =
      (∑ v ∈ S, (neighbors outside rows v).card) + 7 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ v ∈ S, ((neighbors outside rows v).card + 7) := by
        apply sum_congr rfl
        intro v _
        change (degreeSixLabel outside rows spokes).grade v + (7 - spokes v) = _
        rw [degreeSixLabel_grade]
        have hv := bounds.zeroMark v
        omega
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hCharge : (∑ v ∈ O, C v) + (∑ v ∈ O, (2 - C v)) =
      2 * O.card + ∑ v ∈ O, (C v - 2) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ v ∈ O, (2 + (C v - 2)) := sum_congr rfl (fun _ _ => by omega)
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hCount : O.card + S.card = 14 := by
    simpa only [O, univ_inter, card_univ, Fintype.card_fin] using
      card_sdiff_add_card_inter (univ : Finset Vertex) S
  have hRaw' : 84 + (∑ v ∈ O, (C v - 2)) ≤ 5 * (12 - S.card) + ∑ v ∈ S, L.grade v := by
    simpa only [O, C, degreeSixLabel_neighbors] using hRaw
  change S.card ≤ 12 at hWidth
  omega

private theorem sorted_ambient_impossible {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  let L := degreeSixLabel outside rows spokes
  let S := highLabels e K
  let d := fun v : Vertex => 7 - spokes v
  obtain ⟨_, _, hw⟩ := RootCoverageAmbient.ambient_witnesses outside h bounds hSorted hRoot hInd hLocal hSize
  obtain ⟨hWidths, hHot⟩ := optimistic_geometry hw
  have hSingleton (i : Old) (hi : (rows i).card = 1) : 1 ≤ d (oldVertex i) := by
    have hd : (L.neighbors (oldVertex i)).card = 2 := by
      change ((degreeSixLabel outside rows spokes).neighbors (oldVertex i)).card = 2
      rw [degreeSixLabel_neighbors, degree_old, hi]
    by_contra! hSpokes
    change 7 - spokes (oldVertex i) < 1 at hSpokes
    have hSeven := bounds.zeroMark (oldVertex i)
    have hGrade : L.grade (oldVertex i) = 9 := by
      change (L.neighbors (oldVertex i)).card + spokes (oldVertex i) = 9
      omega
    obtain ⟨_, _, _, _, _, hCandidate⟩ :=
      degreeSix_exists_terminal h (oldVertex i) hGrade hd (fun j => (bounds.zeroMark j).trans (by decide))
    exact no_singleton_row bounds hWidths hHot hi hCandidate
  have hD (v : Vertex) : spokeDeficit (neighbors outside rows v).card ≤ d v := by
    simpa only [spokeDeficit, zeroMarkDegreeFiveSpokeCap, d] using
      Nat.sub_le_sub_left (bounds.spokes_le_cap outside v) 7
  have hBudget : globalPrice rows S d ≤ 4 := global_actual_budget h bounds hInd hLocal hSize
  have hLayout := actual_layout rows S d bounds.degree hD hw.independentRows
    (hw.independent false) hSingleton hw.globalLower hBudget
  exact root_layout_impossible hw hLayout

/-- A rooted high graph with outside topology 408 is impossible. Exploit
the actual terminal budgets and a finite table only on the outside support. -/
theorem no_ambient_of_outside_iso {C : SimpleGraph Outside} [DecidableRel C.Adj]
    {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (iso : C ≃g outside)
    (h : DegreeSixAmbient G e (degreeSixLabel C rows spokes)) (bounds : Bounds C rows spokes)
    (hRoot : (degreeSixLabel C rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  obtain ⟨_, _, _, hSorted, hAmbient, hBounds, _, hRoot'⟩ :=
    RootCoverageAmbient.ambient_to_sorted outside iso h bounds hRoot
  exact sorted_ambient_impossible hAmbient hBounds hSorted hRoot' hInd hLocal hSize

theorem no_ambient {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False :=
  no_ambient_of_outside_iso SimpleGraph.Iso.refl h bounds hRoot hInd hLocal hSize

end Erdos151.Order67.RootCoverageGroup408
