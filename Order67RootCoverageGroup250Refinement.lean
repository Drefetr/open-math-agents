import Order67RootCoverageGroup250Ambient
import Order67RootCoverageGroup250RepMasks
import Order67RootCoverageGroup250RawFirst
import Order67RootCoverageGroup250RawLast
import Std.Tactic.BVDecide.LRAT

/-! From an ambient graph in outside topology 250 to a checked contradiction. -/
namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph Std.Tactic.BVDecide.LRAT

private theorem all_raw_checks (r : Fin 8) : Group250RawChecks r := by
  fin_cases r
  · exact group250RawCheck0
  · exact group250RawCheck1
  · exact group250RawCheck2
  · exact group250RawCheck3
  · exact group250RawCheck4
  · exact group250RawCheck5
  · exact group250RawCheck6
  · exact group250RawCheck7

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
variable {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}

private theorem sorted_ambient_impossible
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    (hIndK : G.IsIndepSet K) (hLocalK : OrdinaryLocal G K) (hSizeK : K.card = 12)
    (hCoverage : ∀ {selected rank}, Witnesses rows selected rank →
      ∃ r, Nonempty (graph (representativeRows r) ≃g graph rows)) : False := by
  obtain ⟨_, _, hWitness⟩ := ambient_witnesses h bounds hSorted hRoot hIndK hLocalK hSizeK
  obtain ⟨r, ⟨f⟩⟩ := hCoverage hWitness
  obtain ⟨hAmbient, hBounds, _⟩ := ambient_along_iso f h bounds
  let spokes' := spokes ∘ f
  have hMasks : (degreeSixLabel (representativeRows r) spokes').mask = group250Mask r :=
    funext (group250_mask_matches_representative r)
  have hSpokeCap (i : Vertex) : (degreeSixLabel (representativeRows r) spokes').spokes i ≤
      zeroMarkDegreeFiveSpokeCap ((degreeSixLabel (representativeRows r) spokes').neighbors i).card := by
    rw [degreeSixLabel_neighbors]
    have hGrade : (neighbors (representativeRows r) i).card + spokes' i ≤ 10 := by
      simpa only [degreeSixLabel_grade] using hBounds.grade i
    exact zero_mark_degree_five_spokes_le_cap (hBounds.degree i) hGrade
      (hBounds.zeroMark i) (fun hi => hBounds.noTD i ((degreeSixLabel_grade _ _ i).trans hi))
  exact group250_raw_excluded_of_checks hAmbient hMasks hSpokeCap hIndK hLocalK hSizeK (all_raw_checks r)

/-- Sort the old masks inside the rooted isomorphism class and apply sound
coverage of the screened witnesses by the eight excluded representatives. -/
theorem no_ambient_of_orbit_coverage
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    (hIndK : G.IsIndepSet K) (hLocalK : OrdinaryLocal G K) (hSizeK : K.card = 12)
    (hCoverage : ∀ {R selected rank}, Witnesses R selected rank →
      ∃ r, Nonempty (graph (representativeRows r) ≃g graph R)) : False := by
  let identity : outside ≃g outside := SimpleGraph.Iso.refl
  obtain ⟨sorted, p, hRows, hSorted⟩ := root_mask_exists_sorted_rows identity rows
  let f : graph rows ≃g graph sorted := rootMaskFinGraphIso identity p hRows
  obtain ⟨hAmbient, hBounds, _⟩ := ambient_along_iso f.symm h bounds
  have hfRoot : f (13 : Vertex) = 13 := rootMaskFinGraphIso_root identity p hRows
  have hfInv : f.symm (13 : Vertex) = 13 := by
    apply f.toEquiv.injective
    change f (f.symm (13 : Vertex)) = f (13 : Vertex)
    rw [f.apply_symm_apply, hfRoot]
  have hRootSorted : (degreeSixLabel sorted (spokes ∘ f.symm)).grade 13 = 10 := by
    rw [← hAmbient.labelGrade]
    change bareDegree G (e (f.symm 13)) = 10
    rw [hfInv, h.labelGrade]
    exact hRoot
  exact sorted_ambient_impossible hAmbient hBounds hSorted hRootSorted hIndK hLocalK hSizeK hCoverage

/-- The exact compiled coverage formula yields the ambient contradiction. -/
theorem no_ambient_of_formula250_unsat
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    (hIndK : G.IsIndepSet K) (hLocalK : OrdinaryLocal G K) (hSizeK : K.card = 12)
    (hUnsat : formula250.Unsat) : False :=
  no_ambient_of_orbit_coverage h bounds hRoot hIndK hLocalK hSizeK
    (fun hw => represented_of_formula250_unsat hw hUnsat)

/-- A checked trace for `formula250` suffices to exclude the entire outside
topology from the ambient fourteen-high branch. -/
theorem no_ambient_of_checked_trace
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    (hIndK : G.IsIndepSet K) (hLocalK : OrdinaryLocal G K) (hSizeK : K.card = 12)
    (proof : Array IntAction) (hChecked : check proof formula250) : False :=
  no_ambient_of_formula250_unsat h bounds hRoot hIndK hLocalK hSizeK (check_sound proof formula250 hChecked)

end Erdos151.Order67.RootCoverageGroup250
