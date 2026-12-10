import Order67ThirteenHighTwelveNoEightThreePASingletonNoSelectedTen

/-! Complementary paired crossing classes share every anchor missed by the first. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_twelve_three_p_complementary_pair_sees_missed_anchor
    {G : SimpleGraph (Fin 67)} {T : Finset (Fin 67)} {a x y : Fin 67}
    (hT4 : T.card = 4) (haT : a ∈ T)
    (hx2 : bareContacts G T x = 2) (hy2 : bareContacts G T y = 2)
    (hxa : ¬ Bare G x a) (hxy : Bare G x y) : Bare G y a := by
  let X := T.filter (Bare G x)
  let Y := T.filter (Bare G y)
  have hX2 : X.card = 2 := hx2
  have hY2 : Y.card = 2 := hy2
  have hDisj : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hzX hzY
    have hxz := (mem_filter.mp hzX).2
    have hyz := (mem_filter.mp hzY).2
    exact hxy.2 ⟨ z, hxz.1.symm, hyz.1.symm ⟩
  have hUnion : X ∪ Y = T := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hDisj, hX2, hY2, hT4]
  have haUnion : a ∈ X ∪ Y := hUnion.symm ▸ haT
  rcases mem_union.mp haUnion with haX | haY
  . exact False.elim (hxa (mem_filter.mp haX).2)
  . exact (mem_filter.mp haY).2

#print axioms rank_twelve_three_p_complementary_pair_sees_missed_anchor
end Erdos151.Order67
