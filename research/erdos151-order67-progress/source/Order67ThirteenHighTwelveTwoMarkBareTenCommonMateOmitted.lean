import Order67ThirteenHighTwelveLocalEndpoint

/-! A ten-row endpoint keeps an old high spoke and omits its common mate. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open scoped Classical

theorem bare_ten_common_mate_omitted
    {G : SimpleGraph (Fin 67)} {H D : Finset (Fin 67)} {x y : Fin 67}
    (ha : G.indepNum = 12) (e : Endpoint G H (bareRow G x))
    (hx10 : bareDegree G x = 10) (hD5 : D.card = 5)
    (hDrow : D ⊆ bareRow G x) (hCross : ∀ z ∈ D, Bare G y z) :
    y ∉ e.J := by
  have hKeep := e.retains_contacts D hDrow
  have hSize := e.bare_row_bounds.1
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  have hPos : 0 < (D ∩ e.J).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hPos
  obtain ⟨hzD,hzJ⟩ := mem_inter.mp hz
  intro hyJ
  have hb := hCross z hzD
  exact (e.independent hyJ hzJ hb.1.ne) hb.1

theorem bare_ten_root_and_common_mate_omitted
    {G : SimpleGraph (Fin 67)} {H D : Finset (Fin 67)} {x y : Fin 67}
    (ha : G.indepNum = 12) (e : Endpoint G H (bareRow G x))
    (hx10 : bareDegree G x = 10) (hx5 : ElevenHighThirteen.spokes G H x = 5)
    (hD5 : D.card = 5) (hDrow : D ⊆ bareRow G x)
    (hCross : ∀ z ∈ D, Bare G y z) : x ∉ e.J ∧ y ∉ e.J := by
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  obtain ⟨hSize,_,hKeep,_⟩ := e.bare_row_bounds
  have hr : 0 < e.retainedLow x := by omega
  have hxOut : x ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  exact ⟨hxOut,bare_ten_common_mate_omitted ha e hx10 hD5 hDrow hCross⟩

#print axioms bare_ten_common_mate_omitted
#print axioms bare_ten_root_and_common_mate_omitted
end Erdos151.Order67.AfterIsolation
