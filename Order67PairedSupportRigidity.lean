import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Rigidity of two four-vertex supports in an eight-vertex high graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A vertex in `S \ U` has all its neighbors in `W` in `U \ S`: the
two required crossings into `U` exhaust its degree in `W`, and independence
of `S` puts those crossings outside `S`. -/
private theorem paired_support_neighbors_saturated {n : Nat} {G : SimpleGraph (Fin n)}
    (W S U : Finset (Fin n)) (x : Fin n)
    (hS : G.IsIndepSet S) (hUSub : U ⊆ W)
    (hxS : x ∈ S)
    (hDegree : (W.filter (G.Adj x)).card ≤ 2)
    (hCross : 2 ≤ (U.filter (G.Adj x)).card) :
    W.filter (G.Adj x) = (U \ S).filter (G.Adj x) := by
  have hEq : U.filter (G.Adj x) = (U \ S).filter (G.Adj x) := by
    ext y
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hyU, hxy⟩
      refine ⟨⟨hyU, ?_⟩, hxy⟩
      intro hyS
      exact hS hxS hyS hxy.ne hxy
    · rintro ⟨⟨hyU, _⟩, hxy⟩
      exact ⟨hyU, hxy⟩
  have hSub : (U \ S).filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
    intro y hy
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hUSub (mem_sdiff.mp hy).1, hxy⟩
  have hLower : 2 ≤ ((U \ S).filter (G.Adj x)).card := by rw [← hEq]; exact hCross
  symm
  apply eq_of_subset_of_card_le hSub
  omega

open Classical in
/-- Let `S` and `U` be distinct independent four-subsets of an eight-vertex
set `W`. Each chosen vertex has at most two neighbors in `W`, while every
omitted vertex has at least two neighbors in each corresponding support.
Then any vertex outside both supports has at most three neighbors in `W`.
The result is independent of the global degree or types of the vertices. -/
theorem paired_support_external_degree_le_three {n : Nat} {G : SimpleGraph (Fin n)}
    (W S U : Finset (Fin n)) (w : Fin n)
    (hW : W.card = 8) (hSCard : S.card = 4) (hUCard : U.card = 4)
    (hSSub : S ⊆ W) (hUSub : U ⊆ W) (hNe : S ≠ U)
    (hSInd : G.IsIndepSet S) (hUInd : G.IsIndepSet U)
    (hDegree : ∀ x ∈ S ∪ U, (W.filter (G.Adj x)).card ≤ 2)
    (hCrossS : ∀ x ∈ W \ S, 2 ≤ (S.filter (G.Adj x)).card)
    (hCrossU : ∀ x ∈ W \ U, 2 ≤ (U.filter (G.Adj x)).card)
    (hw : w ∈ W \ (S ∪ U)) : (W.filter (G.Adj w)).card ≤ 3 := by
  let D := S \ U
  let E := U \ S
  have hDsub : D ⊆ W := fun _ hx => hSSub (mem_sdiff.mp hx).1
  have hEsub : E ⊆ W := fun _ hx => hUSub (mem_sdiff.mp hx).1
  have hDnon : D.Nonempty := by
    by_contra h
    have hSub : S ⊆ U := by
      intro x hx
      by_contra hxU
      exact h ⟨x, mem_sdiff.mpr ⟨hx, hxU⟩⟩
    exact hNe (eq_of_subset_of_card_le hSub (by omega))
  have hEnon : E.Nonempty := by
    by_contra h
    have hSub : U ⊆ S := by
      intro x hx
      by_contra hxS
      exact h ⟨x, mem_sdiff.mpr ⟨hx, hxS⟩⟩
    exact hNe (eq_of_subset_of_card_le hSub (by omega)).symm
  have hDSaturates (x : Fin n) (hx : x ∈ D) :
      W.filter (G.Adj x) = E.filter (G.Adj x) := by
    have hx' := mem_sdiff.mp hx
    apply paired_support_neighbors_saturated W S U x hSInd hUSub hx'.1
    · exact hDegree x (mem_union_left _ hx'.1)
    · exact hCrossU x (mem_sdiff.mpr ⟨hDsub hx, hx'.2⟩)
  have hESaturates (x : Fin n) (hx : x ∈ E) :
      W.filter (G.Adj x) = D.filter (G.Adj x) := by
    have hx' := mem_sdiff.mp hx
    apply paired_support_neighbors_saturated W U S x hUInd hSSub hx'.1
    · exact hDegree x (mem_union_right _ hx'.1)
    · exact hCrossS x (mem_sdiff.mpr ⟨hEsub hx, hx'.2⟩)
  have hECard : 2 ≤ E.card := by
    obtain ⟨x, hx⟩ := hDnon
    have hc := hCrossU x (mem_sdiff.mpr ⟨hDsub hx, (mem_sdiff.mp hx).2⟩)
    have hEq : U.filter (G.Adj x) = E.filter (G.Adj x) := by
      have hs := hDSaturates x hx
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
        have hW : y ∈ W.filter (G.Adj x) := mem_filter.mpr ⟨hUSub hyU, hxy⟩
        rw [hs] at hW
        exact hW
      · apply card_le_card
        exact filter_subset_filter _ (fun _ hy => (mem_sdiff.mp hy).1)
    rw [hEq] at hc
    exact Nat.le_trans hc (card_filter_le _ _)
  have hDCard : 2 ≤ D.card := by
    obtain ⟨x, hx⟩ := hEnon
    have hc := hCrossS x (mem_sdiff.mpr ⟨hEsub hx, (mem_sdiff.mp hx).2⟩)
    have hEq : S.filter (G.Adj x) = D.filter (G.Adj x) := by
      have hs := hESaturates x hx
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hyS, hxy⟩ := mem_filter.mp hy
        have hW : y ∈ W.filter (G.Adj x) := mem_filter.mpr ⟨hSSub hyS, hxy⟩
        rw [hs] at hW
        exact hW
      · apply card_le_card
        exact filter_subset_filter _ (fun _ hy => (mem_sdiff.mp hy).1)
    rw [hEq] at hc
    exact Nat.le_trans hc (card_filter_le _ _)
  have hDisj : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro x hxD hxE
    exact (mem_sdiff.mp hxD).2 (mem_sdiff.mp hxE).1
  have hUnionSub : D ∪ E ⊆ W := union_subset hDsub hEsub
  have hSplit := card_sdiff_add_card_eq_card hUnionSub
  have hUnionCard : (D ∪ E).card = D.card + E.card := card_union_of_disjoint hDisj
  have hwW := (mem_sdiff.mp hw).1
  have hwNot := (mem_sdiff.mp hw).2
  have hwDE : w ∉ D ∪ E := by
    intro hh
    rcases mem_union.mp hh with hd | he
    · exact hwNot (mem_union_left _ (mem_sdiff.mp hd).1)
    · exact hwNot (mem_union_right _ (mem_sdiff.mp he).1)
  have hNeighborSub : W.filter (G.Adj w) ⊆ (W \ (D ∪ E)).erase w := by
    intro y hy
    obtain ⟨hyW, hwy⟩ := mem_filter.mp hy
    apply mem_erase.mpr
    refine ⟨hwy.ne.symm, mem_sdiff.mpr ⟨hyW, ?_⟩⟩
    intro hyDE
    rcases mem_union.mp hyDE with hyD | hyE
    · have hh : w ∈ W.filter (G.Adj y) := mem_filter.mpr ⟨hwW, hwy.symm⟩
      rw [hDSaturates y hyD] at hh
      exact hwDE (mem_union_right _ (mem_filter.mp hh).1)
    · have hh : w ∈ W.filter (G.Adj y) := mem_filter.mpr ⟨hwW, hwy.symm⟩
      rw [hESaturates y hyE] at hh
      exact hwDE (mem_union_left _ (mem_filter.mp hh).1)
  have hBound := card_le_card hNeighborSub
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hwW, hwDE⟩)] at hBound
  omega

end Erdos151.Order67
