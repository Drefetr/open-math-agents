import Order67ThirteenHighTwelveWeightedNoAOriginal
import Order67HighCutProjection
import Order67TriangleFreeAtlasNineComplete

/-! At zero marks, the bare high graph is covered by the checked nine-vertex atlas with four attached leaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_no_mark_four_leaf_atlas {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, spokes G H x ≤ 7) →
    ∃ L ⊆ I ∩ H, L.card = 4 ∧ G.IsIndepSet L ∧
      ∃ (k : Fin 1897) (e : Fin 9 ↪ Fin 67), univ.map e = H \ L ∧
        (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
        ∀ x ∈ L, bareDegree G x = 8 ∧ spokes G H x = 7 ∧
          ∃ j : Fin 9, e j ∉ I ∧ ∀ y ∈ H, Bare G x y ↔ y = e j := by
  intro H hSeven
  have hH : H.card = 13 := hHigh
  have hFour := rank_twelve_no_eight_original_maximum_four_eight_seven hG hHigh hNo14 hAlpha hSeven I hI hI12
  change 4 ≤ ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card at hFour
  obtain ⟨L,hL,hSize⟩ := exists_subset_card_eq hFour
  have hSub : L ⊆ I ∩ H := hL.trans (filter_subset _ _)
  have hInd : G.IsIndepSet L := fun x hx y hy => hI (mem_inter.mp (hSub hx)).1 (mem_inter.mp (hSub hy)).1
  have hNine : (H \ L).card = 9 := by
    rw [card_sdiff_of_subset (hSub.trans inter_subset_right),hH,hSize]
  obtain ⟨k,e,hImage,hAdj⟩ := HighCut.label_bare_cut hNine atlasGraphAtNine every_triangle_free_fin9_is_atlas_representative
  refine ⟨L,hSub,hSize,hInd,k,e,hImage,hAdj,?_⟩
  intro x hx
  obtain ⟨_,hb,hc⟩ := mem_filter.mp (hL hx)
  have hxI := (mem_inter.mp (hSub hx)).1
  have hOne : (H.filter (Bare G x)).card = 1 := by
    obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [hEq,hc,hb] at hCut
    change bareContacts G H x = 1
    omega
  obtain ⟨u,hu⟩ := card_eq_one.mp hOne
  have huIn : u ∈ H.filter (Bare G x) := hu.symm ▸ mem_singleton_self u
  obtain ⟨huH,hxu⟩ := mem_filter.mp huIn
  have huI : u ∉ I := fun hh => hI hxI hh hxu.1.ne hxu.1
  have huC : u ∈ H \ L := mem_sdiff.mpr ⟨huH,fun huL => huI (mem_inter.mp (hSub huL)).1⟩
  rw [← hImage] at huC
  obtain ⟨j,_,hj⟩ := mem_map.mp huC
  refine ⟨hb,hc,j,hj ▸ huI,?_⟩
  intro y hy
  rw [hj]
  constructor
  · intro hxy
    have hh : y ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hy,hxy⟩
    simpa [hu] using hh
  · rintro rfl
    exact hxu

#print axioms rank_twelve_no_mark_four_leaf_atlas
end Erdos151.Order67
