import Order67ThirteenHighTwelveLocalEndpoint

/-! Charge any actual set of omitted vertices to the raw terminal score. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (effective)
open scoped Classical

theorem endpoint_raw_omitted_set_floor
    {G : SimpleGraph (Fin 67)} {H I Q : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (hQ : ∀ x ∈ Q, x ∉ e.J) :
    e.floor + (∑ x ∈ Q, (bareContacts G e.J x - 2)) ≤ e.raw := by
  have hSub : Q ⊆ univ \ e.J := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,hQ x hx⟩
  have hCost := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G e.J x - 2)
    hSub (fun _ _ _ => Nat.zero_le _)
  have hRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = effective G e.J + _ at hRaw
  have hFloor := e.floor_le ctx
  omega

#print axioms endpoint_raw_omitted_set_floor
end Erdos151.Order67.AfterIsolation
