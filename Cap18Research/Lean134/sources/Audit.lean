import Endpoint

/-! The user-facing theorem with both safety conditions expanded. -/
namespace Erdos151.Cap18
open Finset

/-- A triangle-free vertex set of size at least nineteen. Each of its
induced edges belongs to a triangle in the ambient graph. -/
theorem nineteen {n : ℕ} (G : SimpleGraph (Fin n))
    (lo : 134 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 19 ≤ S.card ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj z x ∧ G.Adj z y := by
  obtain ⟨S,size,tri,bare⟩ := safe_nineteen_of_134_le lo h4
  refine ⟨S,size,tri,?_⟩
  intro x hx y hy edge
  by_contra no
  exact bare x hx y hy ⟨edge,no⟩

#check @no_cap18_134
#check @nineteen
#print axioms Erdos151.Adaptive.adaptive_walk
#print axioms energy_drop_small
#print axioms Erdos151.GeneralLower.PaidDeletion.DirectBand.energy_erase_small
#print axioms Erdos151.GeneralLower.PaidDeletion.DirectBand.adaptive_walk19
#print axioms project_intrinsic16
#print axioms terminal
#print axioms terminal_close19
#print axioms no_cap18_134_of_floors
#print axioms no_cap18_134
#print axioms safe_nineteen_of_134_le
#print axioms nineteen

end Erdos151.Cap18
