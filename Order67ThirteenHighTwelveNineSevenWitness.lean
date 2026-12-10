import Order67ThirteenHighTwelveTenSeven

/-! Shared (9,7) neighbor forced by a degree-twelve hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- A degree-twelve, two-spoke high has a (9,7) high bare neighbor, which
has a second high bare neighbor distinct from the degree-twelve hub. -/
theorem rank_twelve_degree_twelve_two_spoke_forces_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) (hu2 : spokes G H u = 2) :
    ∃ v q : Fin 67, v ∈ H ∧ q ∈ H ∧ q ≠ u ∧ Bare G u v ∧ Bare G v q ∧
      bareDegree G v = 9 ∧ spokes G H v = 7 := by
  classical
  obtain ⟨v, hvH, huv, hv7, hv9⟩ :=
    thirteen_high_twelve_degree_twelve_two_spoke_witness c hH hAlpha hSpokes huH huDegree hu2
  have hvB : bareDegree G v ≤ 12 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hvExact : bareDegree G v = 9 := by
    by_contra hNot
    have hCases : bareDegree G v = 10 ∨ bareDegree G v = 11 ∨ bareDegree G v = 12 := by omega
    rcases hCases with h10 | h11 | h12
    · have h := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH h10
      omega
    · exact thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes hvH h11 hv7
    · have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hvH h12
      omega
  let N := H.filter (Bare G v)
  have hN2 : N.card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    have hCut2 := (bare_row_cut (G := G) (H := H) v).2
    change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
    change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
    have hN : N.card = bareContacts G H v := rfl
    omega
  have huN : u ∈ N := by
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
    exact mem_filter.mpr ⟨huH, hvu⟩
  have hErase : (N.erase u).card = 1 := by rw [card_erase_of_mem huN, hN2]
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (N.erase u).card)
  have hqu : q ≠ u := (mem_erase.mp hq).1
  have hqN := (mem_erase.mp hq).2
  exact ⟨v, q, hvH, (mem_filter.mp hqN).1, hqu, huv, (mem_filter.mp hqN).2, hvExact, hv7⟩

#print axioms rank_twelve_degree_twelve_two_spoke_forces_nine_seven
end Erdos151.Order67
