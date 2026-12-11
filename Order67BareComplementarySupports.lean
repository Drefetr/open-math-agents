import Order67BarePacking

/-! Two bare-adjacent vertices with two contacts each cover a four-vertex support. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem bare_edge_complementary_two_supports
    {G : SimpleGraph (Fin 67)} {S : Finset (Fin 67)} {x y : Fin 67}
    (hS : S.card = 4) (hx : bareContacts G S x = 2) (hy : bareContacts G S y = 2)
    (hxy : Bare G x y) :
    S.filter (Bare G y) = S \ S.filter (Bare G x) := by
  let X := S.filter (Bare G x)
  let Y := S.filter (Bare G y)
  have hSub : Y ⊆ S \ X := by
    intro v hv
    obtain ⟨hvS,hyv⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hvS,fun hn => hxy.2 ⟨v,(mem_filter.mp hn).2.1.symm,hyv.1.symm⟩⟩
  change Y = S \ X
  exact eq_of_subset_of_card_le hSub (by
    rw [card_sdiff_of_subset (filter_subset _ _),hS,show X.card = 2 from hx,show Y.card = 2 from hy])

#print axioms bare_edge_complementary_two_supports
end Erdos151.Order67
