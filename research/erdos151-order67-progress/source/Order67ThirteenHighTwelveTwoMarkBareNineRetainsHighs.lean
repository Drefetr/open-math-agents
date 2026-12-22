import Order67ThirteenHighTwelveLocalEndpoint

/-! A width-six eleven successor keeps both high spokes of a bare-nine root. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_eleven_width_six_retains_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (e : Endpoint G H (bareRow G u)) (hu7 : spokes G H u = 7)
    (hu9 : bareDegree G u = 9) (hn : e.J.card = 11) (hw : e.width = 6) :
    bareRow G u ∩ H ⊆ e.J := by
  obtain ⟨hSize,hWidth,_,_⟩ := e.bare_row_bounds
  have hLost : ((bareRow G u ∩ H) \ e.J).card = 0 := by omega
  have hEmpty := card_eq_zero.mp hLost
  intro y hy
  by_contra hyJ
  have : y ∈ (bareRow G u ∩ H) \ e.J := mem_sdiff.mpr ⟨hy,hyJ⟩
  simp [hEmpty] at this

#print axioms bare_nine_eleven_width_six_retains_highs
end Erdos151.Order67.AfterIsolation
