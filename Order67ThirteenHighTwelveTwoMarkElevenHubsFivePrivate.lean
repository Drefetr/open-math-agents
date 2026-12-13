import Order67ThirteenHighTwelveTwoMarkElevenFivePrivate

/-! Two selected five-spoke hubs supply the saturation deficit. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_five_spoke_hubs_force_private_five
    {G : SimpleGraph (Fin 67)} {H I A : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (e : Endpoint G H I) (hu : u ∈ H) (hn : e.J.card = 11)
    (hw : e.width = 6) (hk : e.markCount ≤ 2)
    (hr : 5 ≤ e.retainedLow u) (hA : A ⊆ e.J ∩ H)
    (hA2 : A.card = 2) (hSp : ∀ z ∈ A, spokes G H z ≤ 5) :
    5 ≤ (highBarePrivateFiber G H u).card := by
  have hEach (z : Fin 67) (hz : z ∈ A) : 2 ≤ 7 - spokes G H z := by
    have hh := hSp z hz
    omega
  have hSum := sum_le_sum hEach
  simp only [sum_const,smul_eq_mul] at hSum
  have hMono := sum_le_sum_of_subset_of_nonneg (f := fun z => 7 - spokes G H z)
    hA (fun _ _ _ => Nat.zero_le _)
  have hd : 4 ≤ e.deficit := by
    change 4 ≤ ∑ z ∈ e.J ∩ H, (7 - spokes G H z)
    omega
  exact two_mark_eleven_saturated_five_private ctx hH e hu hn hw hk hr hd

#print axioms two_five_spoke_hubs_force_private_five
end Erdos151.Order67.AfterIsolation
