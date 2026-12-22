import Order67ThirteenHighTenSevenNarrow

/-! Common bare neighbours remove an edge in the selected exterior. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem bare_shared_neighbour_column_le_two {G : SimpleGraph (Fin 67)}
    {S : Finset (Fin 67)} {w z p : Fin 67}
    (hS : S.card=3) (hz : z∈S) (hpw : Bare G p w) (hpz : Bare G p z) :
    bareContacts G S w≤2 := by
  have hn : ¬ Bare G w z := by
    intro h
    exact hpw.2 ⟨z,hpz.1.symm,h.1.symm⟩
  have sub : S.filter (Bare G w) ⊆ S.erase z := by
    intro q hq
    obtain ⟨hq,hb⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨fun h => hn (h ▸ hb),hq⟩
  have h := card_le_card sub
  rw [card_erase_of_mem hz,hS] at h
  exact h

#print axioms bare_shared_neighbour_column_le_two
end Erdos151.Order67.RankTenJoint
