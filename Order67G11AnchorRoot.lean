import Order67G11AnchorWitness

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
  obtain ⟨I,L,ind,sub,out,low,bare,ic,lc,_⟩ := retained_witness X
  have bounds := anchor_limits h4 cap ind sub out low bare
  rwa [lc,ic] at bounds

#print axioms retained_anchor_limits
end Erdos151.Order67.G11
