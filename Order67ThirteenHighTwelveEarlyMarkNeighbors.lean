import Order67ThirteenHighTwelveInactiveElevenFive
import Order67ThirteenHighTwelveTwelveFourMarks

/-! A selected high sees only the one omitted mark in an early marked endpoint. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_early_selected_high_mark_contacts
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ e.J)
    (hm : e.marks.card = 4) (hk : e.markCount = 3) :
    ∀ p ∈ e.J, (e.marks.filter (Bare G p)) ⊆ {u} := by
  let U := e.marks
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hOne : (U \ e.J).card = 1 := by
    have hh := card_sdiff_add_card_inter U e.J
    rw [inter_comm] at hh
    change (U \ e.J).card + e.markCount = e.marks.card at hh
    omega
  have hEq : U \ e.J = {u} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp hOne
    have hu : u ∈ U \ e.J := mem_sdiff.mpr ⟨huU,huJ⟩
    have he : u = a := by simpa [ha] using hu
    simpa [he] using ha
  intro p hp x hx
  obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
  have hxJ : x ∉ e.J := fun hxJ => e.independent hp hxJ hpx.1.ne hpx.1
  rw [← hEq]
  exact mem_sdiff.mpr ⟨hxU,hxJ⟩

#print axioms gen03_early_selected_high_mark_contacts
end Erdos151.Order67.LocalEndpoint
