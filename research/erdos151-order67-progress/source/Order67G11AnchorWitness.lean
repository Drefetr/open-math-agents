import Order67G11AnchorLimits

/-! Build an independent set from the root's bare neighbours and the
retained set used by the weighted deletion. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67}

theorem retained_witness (X : SharedRoot G v 13) :
    ∃ I L : Finset (Fin 67), G.IsIndepSet I ∧ L ⊆ I ∧ v ∉ I ∧
      (∀ a ∈ L, bareDegree G a ≤ 5) ∧ (∀ a ∈ L, Bare G v a) ∧
      I.card = bareDegree G v + X.I.card ∧ L.card = bareDegree G v - highBareContacts G v ∧
      (∀ a ∈ I, G.Adj v a) ∧ X.I ⊆ I \ L := by
  let B := univ.filter (Bare G v)
  let I := B ∪ X.I
  let L := B \ highSet G
  have near (x) (hx : x ∈ I) : G.Adj v x := by
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).2.1
    · exact (X.selected x h).1
  have ind : G.IsIndepSet I := by
    intro x hx y hy ne adj
    rcases mem_union.mp hx with xb | xr
    · exact (mem_filter.mp xb).2.2 ⟨y,(near y hy).symm,adj.symm⟩
    rcases mem_union.mp hy with yb | yr
    · exact (mem_filter.mp yb).2.2 ⟨x,(near x hx).symm,adj⟩
    rw [X.image_eq] at xr yr
    obtain ⟨i,hi,rfl⟩ := mem_map.mp xr
    obtain ⟨j,hj,rfl⟩ := mem_map.mp yr
    exact X.ind hi hj (fun eq => ne (congrArg X.e eq)) (X.sub adj)
  have dis : Disjoint B X.I :=
    disjoint_left.mpr fun x xb xr => (X.selected x xr).2 (mem_filter.mp xb).2
  have ic : I.card = bareDegree G v + X.I.card := card_union_of_disjoint dis
  have inter : highSet G ∩ B = (highSet G).filter (Bare G v) := by
    ext x
    simp [B,and_comm]
  have lc : L.card = bareDegree G v - highBareContacts G v := by
    unfold L
    rw [card_sdiff,inter]
    rfl
  have sub : L ⊆ I := sdiff_subset.trans subset_union_left
  have low (x) (hx : x ∈ L) : bareDegree G x ≤ 5 := by
    have hn : ¬ 6 ≤ bareDegree G x :=
      fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  refine ⟨I,L,ind,sub,fun hv => (near v hv).ne rfl,low,
    fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2,ic,lc,near,?_⟩
  exact fun x hx => mem_sdiff.mpr ⟨mem_union_right _ hx,fun h =>
    disjoint_left.mp dis (mem_sdiff.mp h).1 hx⟩

#print axioms retained_witness
end Erdos151.Order67.G11
