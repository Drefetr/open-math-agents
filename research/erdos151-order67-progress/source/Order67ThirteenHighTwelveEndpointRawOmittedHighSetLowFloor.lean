import Order67ThirteenHighTwelveLocalEndpoint

/-! Charge omitted high vertices and all omitted-low excess simultaneously. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (effective lows)
open scoped Classical

theorem endpoint_raw_omitted_high_set_low_floor
    {G : SimpleGraph (Fin 67)} {H I Q : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (hQ : Q ⊆ H) (hOut : ∀ x ∈ Q, x ∉ e.J) :
    e.floor + (∑ x ∈ Q, (bareContacts G e.J x - 2)) + e.lowExcess ≤ e.raw := by
  let B := lows H \ e.J
  have hDis : Disjoint Q B := Finset.disjoint_left.mpr (by
    intro x hxQ hxB
    exact (mem_sdiff.mp (mem_sdiff.mp hxB).1).2 (hQ hxQ))
  have hSub : Q ∪ B ⊆ univ \ e.J := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_sdiff.mpr ⟨mem_univ _,hOut x hx⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have hCost := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G e.J x - 2)
    hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDis] at hCost
  change (∑ x ∈ Q, (bareContacts G e.J x - 2)) + e.lowExcess ≤ _ at hCost
  have hRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = effective G e.J + _ at hRaw
  have hFloor := e.floor_le ctx
  omega

#print axioms endpoint_raw_omitted_high_set_low_floor
end Erdos151.Order67.AfterIsolation
