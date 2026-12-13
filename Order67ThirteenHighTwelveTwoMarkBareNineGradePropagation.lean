import Order67ThirteenHighTwelveTwoMarkBareNineRetainsHighs
import Order67ThirteenHighTwelveTwoMarkBareNineForcesSelectedNine

/-! The actual bare-nine successor propagates grade nine to old high neighbours. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_eleven_propagates_old_high_grade
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H (bareRow G u))
    (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hn : e.J.card = 11) (hw : e.width = 6)
    (hOther : ∀ v ∈ bareRow G u ∩ H,
      (∑ z ∈ (e.J ∩ H).erase v, bareDegree G z) ≤ 45) :
    ∀ v ∈ bareRow G u ∩ H, 9 ≤ bareDegree G v := by
  intro v hv
  have hRet := bare_nine_eleven_width_six_retains_highs e hu7 hu9 hn hw
  exact bare_nine_eleven_raw_forces_selected_nine ctx e hu hu7 hu9 hn hw
    (mem_inter.mpr ⟨hRet hv,(mem_inter.mp hv).2⟩) (hOther v hv)

#print axioms bare_nine_eleven_propagates_old_high_grade
end Erdos151.Order67.AfterIsolation
