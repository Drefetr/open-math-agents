import Order67ThirteenHighTwelveLocalEndpoint

/-! Raw equality forces a retained high to grade nine. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_eleven_raw_forces_selected_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H (bareRow G u))
    (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hn : e.J.card = 11) (hw : e.width = 6) (hv : v ∈ e.J ∩ H)
    (hOther : (∑ z ∈ (e.J ∩ H).erase v, bareDegree G z) ≤ 45) :
    9 ≤ bareDegree G v := by
  obtain ⟨hSize,_,hKeep,hTotal⟩ := e.bare_row_bounds
  have hr : 5 ≤ e.retainedLow u := by omega
  have hout : u ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow u
    omega)
  have hf : e.floor = 74 := by simp [Endpoint.floor,hn]
  have hRoot := e.raw_root_floor ctx hu hout
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + _ at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hSum := sum_erase_add (e.J ∩ H) (bareDegree G) hv
  omega

#print axioms bare_nine_eleven_raw_forces_selected_nine
end Erdos151.Order67.AfterIsolation
