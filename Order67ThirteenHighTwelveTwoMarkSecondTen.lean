import Order67ThirteenHighTwelveTwoMarkOutsideGrade

/-! In a two-mark old probe, the second selected grade-ten high must be its retained outside neighbor. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_second_ten_is_retained_outside
    {x a y : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (f : LocalEndpoint.Endpoint G H (bareRow G a))
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hxF : x ∈ f.J)
    (hyY : y ∈ (H \ e.J).erase x) (hyF : y ∈ f.J)
    (hSelected : ∀ z ∈ e.J ∩ H, bareDegree G z ≤ 9)
    (hCount : 2 ≤ ((f.J ∩ H).filter fun z => bareDegree G z = 10).card)
    (hOutside : ∀ z ∈ (H \ e.J).erase x, bareDegree G z = 10 →
      ∀ t ∈ ((H \ e.J).erase x).erase z, Bare G z t) :
    bareDegree G y = 10 := by
  let A := (f.J ∩ H).filter fun z => bareDegree G z = 10
  change 2 ≤ A.card at hCount
  have hxA : x ∈ A := mem_filter.mpr ⟨mem_inter.mpr ⟨hxF,hxH⟩,hx10⟩
  have hPos : 0 < (A.erase x).card := by rw [card_erase_of_mem hxA]; omega
  obtain ⟨q,hq⟩ := card_pos.mp hPos
  have hqx : q ≠ x := ne_of_mem_erase hq
  obtain ⟨hqS,hq10⟩ := mem_filter.mp (mem_of_mem_erase hq)
  have hqF := (mem_inter.mp hqS).1
  have hqH := (mem_inter.mp hqS).2
  have hqE : q ∉ e.J := fun h => by have hh := hSelected q (mem_inter.mpr ⟨h,hqH⟩); omega
  have hqY : q ∈ (H \ e.J).erase x := mem_erase.mpr ⟨hqx,mem_sdiff.mpr ⟨hqH,hqE⟩⟩
  by_contra hNot
  have hqy : q ≠ y := fun he => hNot (he ▸ hq10)
  have hyy : y ∈ ((H \ e.J).erase x).erase q := mem_erase.mpr ⟨hqy.symm,hyY⟩
  have hBare := hOutside q hqY hq10 y hyy
  exact f.independent hqF hyF hqy hBare.1

#print axioms two_mark_second_ten_is_retained_outside
end Erdos151.Order67.AfterIsolation
