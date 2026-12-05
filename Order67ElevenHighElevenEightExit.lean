import Order67ElevenHighElevenEightGrades
import Order67ElevenHighElevenInitial
import Order67ElevenHighElevenIsolation
import Order67ElevenHighTwelveIsolatedRows
import Order67ElevenHighTwelveSmallEightTerminal

/-! Exclude all eight-spoke highs at ordinary independence eleven. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.eleven_spokes_seven_of_eight_bound (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 := by
  by_contra! hLarge
  have hu8 : spokes G H u = 8 := by have := hSpokes u hu; omega
  let A := H.filter fun v => spokes G H v = 8
  have hMany : 1 ≤ A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hu8⟩⟩
  have hIsolated (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
      (w : Fin 67) (hw : w ∈ H) : ¬ Bare G v w := by
    intro hvw
    have hSpoke := c.eleven_eight_spoke_neighbors_are_low_spokes hAlpha hSpokes hv hv8 hvw.1
    exact (mem_sdiff.mp (mem_filter.mp hSpoke).1).2 hw
  by_cases hFew : A.card ≤ 6
  · exact c.impossible_of_few_isolated_eights_and_low_grade_sum (by omega) hSpokes hIsolated
      (fun _ hv hv8 => bare_grade_eight_of_isolated_eight hIsolated hv hv8)
      (fun _ hv => c.eleven_bare_grade_le_ten_after_isolation hAlpha hSpokes hIsolated hMany hv)
      (fun _ hv hvNot => c.eleven_non_eight_grade_sum_le_fifteen hAlpha hSpokes
        hIsolated hMany hv hvNot) hFew hMany
  · exact c.impossible_of_many_isolated_eight_spoke_highs (by omega) hSpokes hIsolated
      (show 7 ≤ A.card by omega) (Or.inl hAlpha.le)

theorem Context.eleven_spokes_seven (c : Context G H)
    (hAlpha : G.indepNum = 11) {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 :=
  c.eleven_spokes_seven_of_eight_bound hAlpha (fun _ hv => c.eleven_spokes_eight hAlpha hv) hu

#print axioms Context.eleven_spokes_seven

end Erdos151.Order67.ElevenHighThirteen
