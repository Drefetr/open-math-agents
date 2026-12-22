import Order67HighCutProjection
import Order67TriangleFreeAtlasNineComplete
import Order67ThirteenHighTwelveAfterIsolation

/-! Delete an actual minimum-degree unmarked high before applying the Fin9 atlas. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem three_marks_minimum_unmarked_nine_core
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13) (h : AfterIsolation.Conclusion G H)
    (hM : (H.filter fun u => spokes G H u = 8).card = 3) :
    let M := H.filter fun u => spokes G H u = 8
    let U := H \ M
    ∃ (r : Fin 67) (k : Fin 1897) (e : Fin 9 ↪ Fin 67) (R : Finset (Fin 9)),
      r ∈ U ∧ univ.map e = U.erase r ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      (∀ i, i ∈ R ↔ Bare G r (e i)) ∧
      R.card = bareContacts G U r ∧
      (∀ v ∈ U, R.card ≤ bareContacts G U v) ∧
      AtlasIndependentMask (atlasGraphAtNine k) R ∧
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) := by
  intro M U
  have hMH : M ⊆ H := filter_subset _ _
  have hU : U.card = 10 := by
    change (H \ M).card = 10
    rw [card_sdiff_of_subset hMH,hH,hM]
  have hUne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨r,hr,hMin⟩ := Finset.exists_min_image U (fun v => bareContacts G U v) hUne
  have hX : (U.erase r).card = 9 := by rw [card_erase_of_mem hr,hU]
  obtain ⟨k,e,he,hCore⟩ := label_bare_cut hX atlasGraphAtNine
    every_triangle_free_fin9_is_atlas_representative
  let R := univ.filter fun i : Fin 9 => Bare G r (e i)
  have hRow (i : Fin 9) : i ∈ R ↔ Bare G r (e i) := by simp [R]
  have hErase : U.filter (Bare G r) = (U.erase r).filter (Bare G r) := by
    ext v
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨hv,hBare⟩
      exact ⟨⟨hBare.1.ne.symm,hv⟩,hBare⟩
    · rintro ⟨⟨_,hv⟩,hBare⟩
      exact ⟨hv,hBare⟩
  have hCard : R.card = bareContacts G U r := by
    unfold bareContacts
    rw [hErase,← he,filter_map,card_map]
    rfl
  have hRind : AtlasIndependentMask (atlasGraphAtNine k) R := by
    intro i hi j hj hij
    have h1 := (hRow i).mp hi
    have h2 := (hRow j).mp hj
    exact ((hCore i j).mp hij).2 ⟨r,h1.1,h2.1⟩
  have hIso : ∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v := by
    intro u hu v hv huv
    exact ((h.1 u (hMH hu) (mem_filter.mp hu).2).1 v hv) huv.1
  refine ⟨r,k,e,R,hr,he,hCore,hRow,hCard,?_,hRind,hIso⟩
  intro v hv
  rw [hCard]
  exact hMin v hv

#print axioms three_marks_minimum_unmarked_nine_core

/-- The unique empty row represents exactly an isolated high in the physical bare graph. -/
theorem empty_nine_row_iff_isolated_high
    {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)} {r : Fin 67}
    {e : Fin 9 ↪ Fin 67} {R : Finset (Fin 9)}
    (hr : r ∈ H) (hMH : M ⊆ H)
    (he : univ.map e = (H \ M).erase r)
    (hRow : ∀ i, i ∈ R ↔ Bare G r (e i))
    (hIso : ∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) :
    R = ∅ ↔ ∀ v ∈ H, ¬ Bare G r v := by
  constructor
  · intro hR v hv hBare
    by_cases hvM : v ∈ M
    · have hFlip : Bare G v r := ⟨hBare.1.symm,fun ⟨w,hwv,hwr⟩ => hBare.2 ⟨w,hwr,hwv⟩⟩
      exact hIso v hvM r hr hFlip
    · have hne : v ≠ r := hBare.1.ne.symm
      have hvMap : v ∈ univ.map e := by
        rw [he]
        exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hv,hvM⟩⟩
      obtain ⟨i,_,hi⟩ := mem_map.mp hvMap
      have hiR : i ∈ R := (hRow i).mpr (hi.symm ▸ hBare)
      rw [hR] at hiR
      simp at hiR
  · intro hEmpty
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hiH : e i ∈ H := by
      have hiMap : e i ∈ univ.map e := mem_map.mpr ⟨i,mem_univ _,rfl⟩
      rw [he] at hiMap
      exact (mem_sdiff.mp (mem_erase.mp hiMap).2).1
    exact hEmpty (e i) hiH ((hRow i).mp hi)

#print axioms empty_nine_row_iff_isolated_high
end Erdos151.Order67.HighCut
