import Order67ThirteenHighTwelveNoEightFourHighBareEdgeCap

/-! Four exterior high-contact rows as edge indicators. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem four_high_exterior_rows
    {G : SimpleGraph (Fin 67)} {p r q s : Fin 67}
    (hpr : p ≠ r) (hpq : p ≠ q) (hps : p ≠ s)
    (hrq : r ≠ q) (hrs : r ≠ s) (hqs : q ≠ s)
    :
    let O : Finset (Fin 67) := {p,r,q,s}
    let f : ℕ := if Bare G p r then 1 else 0
    let pq : ℕ := if Bare G p q then 1 else 0
    let ps : ℕ := if Bare G p s then 1 else 0
    let rq : ℕ := if Bare G r q then 1 else 0
    let rs : ℕ := if Bare G r s then 1 else 0
    let g : ℕ := if Bare G q s then 1 else 0
    bareContacts G O p = f + pq + ps ∧
      bareContacts G O r = f + rq + rs ∧
      bareContacts G O q = pq + rq + g ∧ bareContacts G O s = ps + rs + g := by
  have hSym : ∀ x y, Bare G x y ↔ Bare G y x := by
    intro x y
    constructor <;> intro h <;> exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hSelf (x : Fin 67) : ¬ Bare G x x := fun h => h.1.ne rfl
  dsimp only
  by_cases epr : Bare G p r <;> by_cases epq : Bare G p q <;> by_cases eps : Bare G p s <;>
    by_cases erq : Bare G r q <;> by_cases ers : Bare G r s <;> by_cases eqs : Bare G q s <;>
    simp [bareContacts, filter_insert, filter_singleton, hpr, hpq, hps, hrq, hrs, hqs, Ne.symm hpr,
      Ne.symm hpq, Ne.symm hps, Ne.symm hrq, Ne.symm hrs, Ne.symm hqs,
      hSelf, epr, epq, eps, erq, ers, eqs, hSym]

#print axioms four_high_exterior_rows
end Erdos151.Order67
