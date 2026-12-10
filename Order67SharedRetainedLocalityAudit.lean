import Order67TwelveHighUpperInitial

/-! Rank-independent transfer from a successor contact cap to locality. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)

/-- An independent set retaining at least `k + 2` low bare contacts to a high
is local if every independent successor-sized set omitting that high retains at
most `k`. An ordinary enlargement loses at most one retained contact. -/
theorem retained_contacts_local_of_successor_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {k : ℕ}
    (hu : u ∈ H) (hI : G.IsIndepSet I)
    (hKeep : k + 2 ≤ bareContacts G (I \ H) u)
    (hCap : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = I.card + 1 →
      u ∈ H \ J → bareContacts G (J \ H) u ≤ k) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hLoss := low_contacts_drop_at_most_one (H := H) u hStep
  have huJ := omitted_of_positive_low_contacts (H := H) hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hBound := hCap J hJ hStep.size (mem_sdiff.mpr ⟨hu, huJ⟩)
  omega

#print axioms retained_contacts_local_of_successor_cap
end Erdos151.Order67