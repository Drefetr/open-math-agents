import Order67ResidualDensityTwelveThree

/-! Graph facts underlying the row and pair checks in the residual cut. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A selected cross-mask contains no triangle in the seven-vertex side. -/
theorem residual_cut_row_triangle_free {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (x : Fin n) (S : Finset (Fin n)) :
    G.CliqueFreeOn ((S.filter (G.Adj x) : Finset (Fin n)) : Set (Fin n)) 3 := by
  intro T hT hcl
  apply hG _ (hcl.insert (a := x) ?_)
  intro w hw
  exact (mem_filter.mp (hT hw)).2

open Classical in
/-- Common cross-neighbors of an adjacent pair are independent. -/
theorem residual_cut_adjacent_pair_common_independent {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {x y : Fin n} (hxy : G.Adj x y) (S : Finset (Fin n)) :
    G.IsIndepSet ((S.filter (fun z => G.Adj x z ∧ G.Adj y z) : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb hab
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  intro hAdj
  have ht : G.IsNClique 3 ({y, a, b} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨y, a, b, ha'.2, hb'.2, hAdj, rfl⟩
  apply hG _ (ht.insert (a := x) ?_)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hxy
  · exact ha'.1
  · exact hb'.1

open Classical in
/-- Common misses of a nonadjacent pair form a clique. -/
theorem residual_cut_nonadjacent_pair_common_misses_clique {n : Nat} {G : SimpleGraph (Fin n)}
    (hGc : Gᶜ.CliqueFree 4) {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y)
    (S : Finset (Fin n)) (hx : x ∉ S) (hy : y ∉ S) :
    G.IsClique ((S.filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z) : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb hab
  have haS := (mem_filter.mp ha).1
  have hbS := (mem_filter.mp hb).1
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hax : a ≠ x := fun he => hx (he ▸ haS)
  have hay : a ≠ y := fun he => hy (he ▸ haS)
  have hbx : b ≠ x := fun he => hx (he ▸ hbS)
  have hby : b ≠ y := fun he => hy (he ▸ hbS)
  by_contra hn
  have ht : Gᶜ.IsNClique 3 ({x, y, a} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨x, y, a, (G.compl_adj _ _).mpr ⟨hxy, hxy'⟩,
      (G.compl_adj _ _).mpr ⟨hax.symm, ha'.1⟩,
      (G.compl_adj _ _).mpr ⟨hay.symm, ha'.2⟩, rfl⟩
  apply hGc _ (ht.insert (a := b) ?_)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact (G.compl_adj _ _).mpr ⟨hbx, fun h => hb'.1 h.symm⟩
  · exact (G.compl_adj _ _).mpr ⟨hby, fun h => hb'.2 h.symm⟩
  · exact (G.compl_adj _ _).mpr ⟨hab.symm, fun h => hn h.symm⟩

end Erdos151.Order67
