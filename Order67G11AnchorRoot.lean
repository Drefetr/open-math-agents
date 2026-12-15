import Order67G11AnchorLimits

/-! Transfer the independent-set bounds to the exact retained set used by
the weighted deletion at each root. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67}

theorem retained_anchor_limits (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13) (X : SharedRoot G v 13) :
    (11 ≤ bareDegree G v + X.I.card → bareDegree G v - highBareContacts G v ≤ 6) ∧
    (13 ≤ bareDegree G v + X.I.card → bareDegree G v - highBareContacts G v ≤ 5) := by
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
  have bounds := anchor_limits (v := v) h4 cap ind sub (fun hv => (near v hv).ne rfl)
    low (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)
  rwa [lc,ic] at bounds

#print axioms retained_anchor_limits
end Erdos151.Order67.G11
