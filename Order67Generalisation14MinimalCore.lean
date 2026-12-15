import RootedSpokeExtension
import Order67Reduction

/-! A minimal uncolourable subgraph has degree at least eight at each active vertex. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph RootedColoring
open scoped Classical

def NoGoodColour {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ ∃ c : Fin n → Fin n → Bool, GoodEdgeColoring G c

theorem exists_minimal_uncolourable_core {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hn : NoGoodColour G) :
    ∃ Q : SimpleGraph (Fin n), Q ≤ G ∧ Q.CliqueFree 4 ∧ NoGoodColour Q ∧
      (∀ J : SimpleGraph (Fin n), J ≤ Q → J.edgeFinset.card < Q.edgeFinset.card →
        ∃ c, GoodEdgeColoring J c) ∧ ∀ v, 0<Q.degree v → 8≤Q.degree v := by
  classical
  let P (k : Nat) := ∃ Q : SimpleGraph (Fin n), Q ≤ G ∧ NoGoodColour Q ∧ Q.edgeFinset.card=k
  have hex : ∃ k, P k := ⟨_,G,le_rfl,hn,rfl⟩
  obtain ⟨Q,hQ,hnQ,hsize⟩ := Nat.find_spec hex
  have h4 := hG.anti hQ
  have hMin (J : SimpleGraph (Fin n)) (hJ : J ≤ Q) (hs : J.edgeFinset.card < Q.edgeFinset.card) :
      ∃ c, GoodEdgeColoring J c := by
    by_contra no
    have h := Nat.find_min' hex (show P J.edgeFinset.card from ⟨J,hJ.trans hQ,no,rfl⟩)
    omega
  refine ⟨Q,hQ,h4,hnQ,hMin,?_⟩
  intro v hp
  by_contra! hd
  let J := Q.deleteIncidenceSet v
  have hE := Q.card_edgeFinset_deleteIncidenceSet v
  have hL := Q.degree_le_card_edgeFinset (v:=v)
  have hlt : J.edgeFinset.card < Q.edgeFinset.card := by dsimp [J]; omega
  obtain ⟨c,hc⟩ := hMin J (Q.deleteIncidenceSet_le v) (by
    convert! hlt using 1 <;> congr 3 <;> apply Subsingleton.elim)
  obtain ⟨c',hc',_⟩ := exists_restore_color Q v h4 (by omega)
    Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 c hc
  exact hnQ ⟨c',hc'⟩

#print axioms exists_minimal_uncolourable_core
end Erdos151.Order67.G14
