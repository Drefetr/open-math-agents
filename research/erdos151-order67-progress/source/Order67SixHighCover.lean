import Mathlib.Combinatorics.SimpleGraph.Clique

/-! The incompatible high-neighbor covers at independence nine. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- On six vertices, independent four-sets cannot avoid each vertex if every
vertex has a neighbor and the two vertices outside one such set both meet it. -/
theorem false_of_avoidable_independent_fours {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H X : Finset V} (hH : H.card = 6) (hX : X.card = 4)
    (hXH : X ⊆ H) (hXI : G.IsIndepSet X)
    (hNoIso : ∀ w ∈ H, ∃ x ∈ H, G.Adj w x)
    (hMeet : ∀ v ∈ H \ X, ∃ x ∈ X, G.Adj v x)
    (hAvoid : ∀ w ∈ H, ∃ J : Finset V, J ⊆ H ∧ J.card = 4 ∧ G.IsIndepSet J ∧ w ∉ J) :
    False := by
  classical
  let Y := H \ X
  have hY : Y.card = 2 := by simp [Y, card_sdiff_of_subset hXH, hH, hX]
  let neighbor (v : V) : V := if hv : v ∈ Y then Classical.choose (hMeet v hv) else v
  have hNeighbor {v : V} (hv : v ∈ Y) : neighbor v ∈ X ∧ G.Adj v (neighbor v) := by
    simpa only [neighbor, dif_pos hv] using Classical.choose_spec (hMeet v hv)
  have hSub : X ⊆ Y.image neighbor := by
    intro w hw
    obtain ⟨J, hJH, hJ, hJI, hwJ⟩ := hAvoid w (hXH hw)
    let O := H \ J
    have hO : O.card = 2 := by simp [O, card_sdiff_of_subset hJH, hH, hJ]
    have hCommon : (X ∩ J).Nonempty := by
      by_contra hEmpty
      have hXO : X ⊆ O := by
        intro x hx
        refine mem_sdiff.mpr ⟨hXH hx, fun hxJ => ?_⟩
        exact hEmpty ⟨x, mem_inter.mpr ⟨hx, hxJ⟩⟩
      have hCost := card_le_card hXO
      omega
    obtain ⟨u, huY, huJ⟩ : ∃ u ∈ Y, u ∉ J := by
      by_contra! hAll
      obtain ⟨x, hx⟩ := hCommon
      obtain ⟨hxX, hxJ⟩ := mem_inter.mp hx
      obtain ⟨y, hyH, hxy⟩ := hNoIso x (hXH hxX)
      by_cases hyX : y ∈ X
      · exact hXI hxX hyX hxy.ne hxy
      · exact hJI hxJ (hAll y (mem_sdiff.mpr ⟨hyH, hyX⟩)) hxy.ne hxy
    have hu := mem_sdiff.mp huY
    have hwu : w ≠ u := fun heq => hu.2 (heq ▸ hw)
    have hOEq : ({w, u} : Finset V) = O := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sdiff.mpr ⟨hXH hw, hwJ⟩
        · obtain rfl := mem_singleton.mp hx
          exact mem_sdiff.mpr ⟨hu.1, huJ⟩
      · rw [hO, card_pair hwu]
    have hYOther : (Y.erase u).Nonempty := by
      rw [← card_pos, card_erase_of_mem huY, hY]
      decide
    obtain ⟨v, hv⟩ := hYOther
    obtain ⟨hvu, hvY⟩ := mem_erase.mp hv
    obtain ⟨hvH, hvX⟩ := mem_sdiff.mp hvY
    have hvJ : v ∈ J := by
      by_contra hvJ
      have hvO : v ∈ O := mem_sdiff.mpr ⟨hvH, hvJ⟩
      rw [← hOEq] at hvO
      rcases mem_insert.mp hvO with rfl | hvO
      · exact hvX hw
      · exact hvu (mem_singleton.mp hvO)
    obtain ⟨hnX, hvn⟩ := hNeighbor hvY
    have hEq : neighbor v = w := by
      by_contra hne
      have hnJ : neighbor v ∈ J := by
        by_contra hnJ
        have hnO : neighbor v ∈ O := mem_sdiff.mpr ⟨hXH hnX, hnJ⟩
        rw [← hOEq] at hnO
        rcases mem_insert.mp hnO with hnw | hnu
        · exact hne hnw
        · exact hu.2 ((mem_singleton.mp hnu) ▸ hnX)
      exact hJI hvJ hnJ hvn.ne hvn
    exact mem_image.mpr ⟨v, hvY, hEq⟩
  have hBound := (card_le_card hSub).trans (card_image_le (s := Y) (f := neighbor))
  omega

#print axioms false_of_avoidable_independent_fours

end Erdos151.Order67
