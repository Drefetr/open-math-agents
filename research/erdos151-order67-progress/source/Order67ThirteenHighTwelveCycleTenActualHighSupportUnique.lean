import Order67ThirteenHighTwelveCycleTenHalfGraphTransport

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem cycle_ten_actual_high_support_missing_vertex_unique
    (G : SimpleGraph (Fin 67)) (f : Fin 10 → Fin 67) (hf : Function.Injective f)
    (hEdges : ∀ i j, cycle10Adj i j → G.Adj (f i) (f j))
    (M S T : Finset (Fin 67)) (hMc : M.card = 3)
    (hDis : Disjoint M (univ.image f))
    (hSM : M ⊆ S) (hTM : M ⊆ T)
    (hSsub : S ⊆ M ∪ univ.image f) (hTsub : T ⊆ M ∪ univ.image f)
    (hSc : S.card = 8) (hTc : T.card = 8)
    (hSi : G.IsIndepSet S) (hTi : G.IsIndepSet T)
    (x : Fin 67) (hx : x ∈ univ.image f) (hxS : x ∉ S) (hxT : x ∉ T) : S = T := by
  let A : Finset (Fin 10) := univ.filter fun i => f i ∈ S
  let B : Finset (Fin 10) := univ.filter fun i => f i ∈ T
  have hAS : A.image f ⊆ S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  have hBT : B.image f ⊆ T := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  have hSA : S = M ∪ A.image f := by
    ext z
    constructor
    · intro hz
      rcases mem_union.mp (hSsub hz) with hzM | hzF
      · exact mem_union_left _ hzM
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hzF
        exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩)
    · intro hz
      rcases mem_union.mp hz with hzM | hzA
      · exact hSM hzM
      · exact hAS hzA
  have hTB : T = M ∪ B.image f := by
    ext z
    constructor
    · intro hz
      rcases mem_union.mp (hTsub hz) with hzM | hzF
      · exact mem_union_left _ hzM
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hzF
        exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩)
    · intro hz
      rcases mem_union.mp hz with hzM | hzB
      · exact hTM hzM
      · exact hBT hzB
  have hAc : A.card = 5 := by
    have hd : Disjoint M (A.image f) := hDis.mono_right (image_mono f (subset_univ A))
    have hh := card_union_of_disjoint hd
    rw [← hSA, hSc, hMc, card_image_of_injective A hf] at hh
    omega
  have hBc : B.card = 5 := by
    have hd : Disjoint M (B.image f) := hDis.mono_right (image_mono f (subset_univ B))
    have hh := card_union_of_disjoint hd
    rw [← hTB, hTc, hMc, card_image_of_injective B hf] at hh
    omega
  have hAi : G.IsIndepSet (A.image f : Finset (Fin 67)) := by
    intro a ha b hb hab hadj
    exact hSi (hAS ha) (hAS hb) hab hadj
  have hBi : G.IsIndepSet (B.image f : Finset (Fin 67)) := by
    intro a ha b hb hab hadj
    exact hTi (hBT ha) (hBT hb) hab hadj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hiA : i ∉ A := fun hh => hxS ((mem_filter.mp hh).2)
  have hiB : i ∉ B := fun hh => hxT ((mem_filter.mp hh).2)
  have hEq := cycle_ten_graph_halves_missing_vertex_unique G f hf hEdges A B i hAc hBc hAi hBi hiA hiB
  rw [hSA,hTB,hEq]

#print axioms cycle_ten_actual_high_support_missing_vertex_unique
end Erdos151.Order67.AfterIsolation
