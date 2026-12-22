import Order67DegreeFiveRootedAmbient
import Order67HighAmbientIso
import Order67RootCoverageGroup250Closed
import Order67RootCoverageGroup250Outside
import Order67RootCoverageGroup251

/-! Apply the first two topology exclusions to the physical outside graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n} {K : Finset (Fin n)}

/-- The outside graph of a degree-five branch cannot have a degree-six vertex. -/
theorem degree_five_outside_degree_at_most_five
    (h : DegreeSixAmbient G e (degreeFiveRootedLabel G e))
    (hDegree : ∀ i, ((degreeFiveRootedLabel G e).neighbors i).card ≤ 5) (j : Fin 8) :
    (univ.filter ((degreeFiveOutsideGraph G e).Adj j)).card ≤ 5 := by
  have hPhysical := degree_five_outside_degree_le (G := G) e j
  rw [← h.high_degree_eq] at hPhysical
  exact hPhysical.trans (hDegree (degreeFiveOutsideIndex j))

/-- Exclude topology 250 from the actual outside graph through an isomorphism. -/
theorem degree_five_outside250_impossible
    (iso : degreeFiveOutsideGraph G e ≃g RootCoverageGroup250.outside)
    (h : DegreeSixAmbient G e (degreeFiveRootedLabel G e))
    (hDegree : ∀ i, ((degreeFiveRootedLabel G e).neighbors i).card ≤ 5)
    (hGrade : ∀ i, (degreeFiveRootedLabel G e).grade i ≤ 10)
    (hMark : ∀ i, (degreeFiveRootedLabel G e).spokes i ≤ 7)
    (hNoTD : ∀ i, (degreeFiveRootedLabel G e).grade i = 10 → (degreeFiveRootedLabel G e).spokes i ≤ 5)
    (hRoot : (degreeFiveRootedLabel G e).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  obtain ⟨_, _, _, _, hAmbient, hBounds, _, hRoot', hInd', hLocal', hSize'⟩ :=
    RootCoverageGroup250.outside_ambient_to_sorted iso h hDegree hGrade hMark hNoTD hRoot hInd hLocal hSize
  exact RootCoverageGroup250.no_ambient hAmbient hBounds hRoot' hInd' hLocal' hSize'

/-- Exclude the complete bipartite outside topology 251 from the physical graph. -/
theorem degree_five_outside251_impossible
    (iso : degreeFiveOutsideGraph G e ≃g RootCoverageGroup251.outside)
    (h : DegreeSixAmbient G e (degreeFiveRootedLabel G e))
    (hDegree : ∀ i, ((degreeFiveRootedLabel G e).neighbors i).card ≤ 5)
    (hGrade : ∀ i, (degreeFiveRootedLabel G e).grade i ≤ 10)
    (hMark : ∀ i, (degreeFiveRootedLabel G e).spokes i ≤ 7)
    (hNoTD : ∀ i, (degreeFiveRootedLabel G e).grade i = 10 → (degreeFiveRootedLabel G e).spokes i ≤ 5)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  classical
  let rows : RootCoverageGroup251.Rows := fun i => (degreeFiveCrossRows G e i).map iso.toEquiv.toEmbedding
  let f : rootMaskFinGraph (degreeFiveOutsideGraph G e) (degreeFiveCrossRows G e) ≃g
      RootCoverageGroup251.graph rows := rootMaskFinGraphIso iso (Equiv.refl _) (fun _ => rfl)
  let e' := f.symm.toEquiv.toEmbedding.trans e
  let L := degreeFiveRootedLabel G e
  let L' := RootCoverageGroup250.outsideDegreeSixLabel RootCoverageGroup251.outside rows (L.spokes ∘ f.symm)
  have hRel (i j : Fin 14) : j ∈ L'.neighbors i ↔ f.symm j ∈ L.neighbors (f.symm i) := by
    change j ∈ (RootCoverageGroup250.outsideDegreeSixLabel RootCoverageGroup251.outside rows
      (L.spokes ∘ f.symm)).neighbors i ↔
      f.symm j ∈ (RootCoverageGroup250.outsideDegreeSixLabel (degreeFiveOutsideGraph G e)
        (degreeFiveCrossRows G e) (fun i => bareContacts G (univ \ univ.map e) (e i))).neighbors (f.symm i)
    rw [RootCoverageGroup250.outsideDegreeSixLabel_neighbors, RootCoverageGroup250.outsideDegreeSixLabel_neighbors]
    exact f.symm.map_rel_iff.symm
  obtain ⟨hA, _, _, hCard, hG⟩ := degreeSix_ambient_along_equiv f.symm.toEquiv h hRel (fun _ => rfl)
  have hNeigh (i : Fin 14) : RootCoverageGroup251.neighbors rows i = L'.neighbors i := by
    ext j
    exact (by simp [RootCoverageGroup251.neighbors] :
      j ∈ RootCoverageGroup251.neighbors rows i ↔ (RootCoverageGroup251.graph rows).Adj i j).trans
        (RootCoverageGroup250.outsideDegreeSixLabel_neighbors _ _ _ i j).symm
  have hBare (i j : Fin 14) : j ∈ RootCoverageGroup251.neighbors rows i ↔ Bare G (e' i) (e' j) := by
    rw [hNeigh]
    exact hA.bare i j
  exact RootCoverageGroup251.ambient_excluded e' rows hBare hInd hSize hA.lowDegree
    (fun i => by rw [hNeigh, hCard]; exact hDegree (f.symm i))
    (fun i => by rw [hA.labelGrade, hG]; exact hGrade (f.symm i))
    (fun i => by rw [hA.spokes]; exact hMark (f.symm i))
    (fun i hi => by
      rw [hA.spokes]
      exact hNoTD (f.symm i) ((hG i).symm.trans ((hA.labelGrade i).symm.trans hi)))
    ((hA.floors K hInd hLocal).2.2.2 hSize)

/-- An actual maximum-degree-ten center in the degree-five branch supplies
a triangle-free outside graph that avoids the first excluded topologies. -/
theorem degree_five_actual_outside_restrictions
    (H : Finset (Fin n)) (hH : H.card = 14) {x : Fin n} (hx : x ∈ H)
    (hTen : bareDegree G x = 10)
    (hHigh : ∀ v ∈ H, bareContacts G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hMax : ∀ J : Finset (Fin n), G.IsIndepSet J → J.card ≤ 12)
    (hFloors : ∀ J : Finset (Fin n), G.IsIndepSet J → OrdinaryLocal G J →
      let pack := ∑ z ∈ univ \ J, min (bareContacts G J z) 2
      (J.card = 9 → 52 ≤ pack) ∧ (J.card = 10 → 63 ≤ pack) ∧
        (J.card = 11 → 74 ≤ pack) ∧ (J.card = 12 → 84 ≤ pack))
    (hInd : G.IsIndepSet K) (hSize : K.card = 12) :
    ∃ e : Fin 14 ↪ Fin n, univ.map e = H ∧ e 13 = x ∧
      (∀ i j k, (degreeFiveOutsideGraph G e).Adj i j → (degreeFiveOutsideGraph G e).Adj j k →
        ¬ (degreeFiveOutsideGraph G e).Adj i k) ∧
      (∀ j, (univ.filter ((degreeFiveOutsideGraph G e).Adj j)).card ≤ 5) ∧
      (¬ Nonempty (degreeFiveOutsideGraph G e ≃g RootCoverageGroup250.outside)) ∧
      (¬ Nonempty (degreeFiveOutsideGraph G e ≃g RootCoverageGroup251.outside)) := by
  obtain ⟨e, hMap, hxLabel, hAmbient, hRoot⟩ := degree_five_rooted_ambient_exists H hH hx hTen
    (hHigh x hx) (hNoTD x hx hTen) hLow hMax hFloors
  have hMember (i : Fin 14) : e i ∈ H := hMap ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hLDegree (i : Fin 14) : ((degreeFiveRootedLabel G e).neighbors i).card ≤ 5 := by
    rw [hAmbient.high_degree_eq, hMap]
    exact hHigh (e i) (hMember i)
  have hLGrade (i : Fin 14) : (degreeFiveRootedLabel G e).grade i ≤ 10 := by
    rw [← hAmbient.labelGrade]
    exact hGrade (e i) (hMember i)
  have hLMark (i : Fin 14) : (degreeFiveRootedLabel G e).spokes i ≤ 7 := by
    rw [← hAmbient.spokes, hMap]
    exact hMark (e i) (hMember i)
  have hLNoTD (i : Fin 14) (hi : (degreeFiveRootedLabel G e).grade i = 10) :
      (degreeFiveRootedLabel G e).spokes i ≤ 5 := by
    rw [← hAmbient.spokes, hMap]
    exact hNoTD (e i) (hMember i) ((hAmbient.labelGrade i).trans hi)
  obtain ⟨R, m, hRInd, hRLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hInd
  have hRSize : R.card = 12 := by
    have hc := (enlargement_chain_bounds hChain.toEnlargementChain).1
    have hm := hMax R hRInd
    omega
  refine ⟨e, hMap, hxLabel, degree_five_outside_triangle_free e,
    degree_five_outside_degree_at_most_five hAmbient hLDegree, ?_, ?_⟩
  · rintro ⟨iso⟩
    exact degree_five_outside250_impossible iso hAmbient hLDegree hLGrade hLMark hLNoTD hRoot hRInd hRLocal hRSize
  · rintro ⟨iso⟩
    exact degree_five_outside251_impossible iso hAmbient hLDegree hLGrade hLMark hLNoTD hRInd hRLocal hRSize

end Erdos151.Order67
