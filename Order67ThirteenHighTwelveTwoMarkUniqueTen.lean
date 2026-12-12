import Order67ThirteenHighTwelveTwoMarkOutsideNineSeven

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- In the saturated two-mark support, if all four outside highs are (9,7),
the omitted root is the only grade-ten high. -/
theorem two_mark_root_only_grade_ten
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hQ : ∀ z ∈ (e.J ∩ H) \ e.marks, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hYQ : ∀ z ∈ (H \ e.J).erase x, bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∀ z ∈ H, bareDegree G z = 10 → z = x := by
  intro z hzH hz10
  by_contra hzx
  by_cases hzJ : z ∈ e.J
  · by_cases hzM : z ∈ e.marks
    · have hz8 := (mem_filter.mp hzM).2
      have hZero := hIso z hzH hz8
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) z
      rw [he] at hc
      omega
    · have hQz := hQ z (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzJ,hzH⟩,hzM⟩)
      omega
  · have hzY : z ∈ (H \ e.J).erase x := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
    have hQz := hYQ z hzY
    omega

#print axioms two_mark_root_only_grade_ten
end Erdos151.Order67.AfterIsolation
