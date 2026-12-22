import Order67ThirteenHighTwelveTwoMarkElevenHubsFivePrivate

/-! The actual bare-nine root supplies the five retained low spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_eleven_two_hubs_five_private
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (e : Endpoint G H (bareRow G u)) (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hu9 : bareDegree G u = 9) (hn : e.J.card = 11)
    (hw : e.width = 6) (hk : e.markCount ≤ 2)
    (hA : A ⊆ e.J ∩ H) (hA2 : A.card = 2)
    (hSp : ∀ z ∈ A, spokes G H z ≤ 5) :
    5 ≤ (highBarePrivateFiber G H u).card := by
  obtain ⟨hSize,_,hKeep,_⟩ := e.bare_row_bounds
  have hr : 5 ≤ e.retainedLow u := by omega
  exact two_five_spoke_hubs_force_private_five ctx hH e hu hn hw hk hr hA hA2 hSp

#print axioms bare_nine_eleven_two_hubs_five_private
end Erdos151.Order67.AfterIsolation
