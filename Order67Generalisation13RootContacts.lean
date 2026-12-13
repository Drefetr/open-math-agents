import Order67NormalForm

/-! Original-graph incidences for the order-67 low-spoke bound. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

abbrev Graph := SimpleGraph (Fin 67)

noncomputable def outside (G : Graph) (v : Fin 67) : Finset (Fin 67) :=
  univ.filter fun x => x ≠ v ∧ ¬ G.Adj v x

def Eligible (G : Graph) (v y x : Fin 67) : Prop :=
  G.Adj y x ∧ (Bare G v y → Bare G y x)

noncomputable def contacts (G : Graph) (v : Fin 67) : ℕ :=
  ∑ x ∈ outside G v, ((G.neighborFinset v).filter fun y => Eligible G v y x).card

def Dominates (G : Graph) (v : Fin 67) : Prop :=
  ∀ x ∈ outside G v, ∃ y, G.Adj v y ∧ G.Adj x y

theorem contacts_by_neighbor (G : Graph) (v : Fin 67) :
    contacts G v = ∑ y ∈ G.neighborFinset v, ((outside G v).filter (Eligible G v y)).card := by
  classical
  unfold contacts
  simp only [card_filter]
  exact sum_comm

#print axioms contacts_by_neighbor
end Erdos151.Order67.G13