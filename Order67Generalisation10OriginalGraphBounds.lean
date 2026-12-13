import Order67Generalisation10RootLunaAdapter
import Order67Generalisation10ScalarGraphReduction

/-! Apply the scalar table to every physical graph satisfying the safety and clique bounds. -/
namespace Erdos151.Order67.Scalar
open SimpleGraph Finset
open scoped Classical

theorem retained_root_deletion : RetainedRootDeletion := by
  intro s n G hG hs v
  obtain ⟨k,hk,J,hJ,hCap,hEdge⟩ :=
    Generalisation10.RootLuna.retained_root_deletion_adapter G hG hs v
  exact ⟨k,hk,J.edgeFinset.card,⟨J,hJ,hCap,rfl⟩,hEdge⟩

theorem order_le_seventy_nine_of_safe_cap_thirteen {n : Nat}
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hs : ∀ T, Safe G T → T.card≤13) : n≤79 :=
  (graph_order_and_edges_of_retained_root_deletion retained_root_deletion).1 G hG hs

theorem order_sixty_seven_edges_at_least_three_hundred (G : SimpleGraph (Fin 67))
    (hG : G.CliqueFree 4) (hs : ∀ T, Safe G T → T.card≤13) : 300≤G.edgeFinset.card :=
  (graph_order_and_edges_of_retained_root_deletion retained_root_deletion).2 G hG hs

#print axioms retained_root_deletion
#print axioms order_le_seventy_nine_of_safe_cap_thirteen
#print axioms order_sixty_seven_edges_at_least_three_hundred
end Erdos151.Order67.Scalar
