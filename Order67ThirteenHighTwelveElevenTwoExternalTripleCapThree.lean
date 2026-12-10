import Order67ThirteenHighTwelveElevenTwoExternalEleven

/-! Three-deficit external-triple cap at an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open Classical in
/-- An independent external triple with deficit at most three has all grades
at most nine. -/
theorem rank_twelve_eleven_two_independent_external_triple_deficit_three_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hWind : G.IsIndepSet ((H \ bareRow G u).erase u))
    (hDelta : (∑ x ∈ (H \ bareRow G u).erase u, (7 - spokes G H x)) ≤ 3) :
    ∀ q ∈ (H \ bareRow G u).erase u, bareDegree G q ≤ 9 := by
  let B := bareRow G u
  let W := (H \ B).erase u
  change (∑ x ∈ W, (7 - spokes G H x)) ≤ 3 at hDelta
  intro q hqW
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hqu : q ≠ u := ne_of_mem_erase hqW
  have hqTerm := single_le_sum (s := W) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hqW
  have hs := hSpokes q hqH
  have hqLow : 4 ≤ spokes G H q := by omega
  have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  have hSelected : bareRow G q ∩ H ⊆ B := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hqx := (mem_filter.mp hxC).2
    by_contra hxB
    by_cases hxu : x = u
    · subst x
      exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqx.1.symm, fun ⟨z, huz, hqz⟩ => hqx.2 ⟨z, hqz, huz⟩⟩⟩)
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      exact hWind hqW hxW hqx.1.ne hqx.1
  by_contra! hn
  by_cases hq11 : bareDegree G q = 11
  · exact rank_twelve_eleven_two_external_eleven_four_requires_external_neighbor c hH hAlpha hSpokes
      huH hu11 hu2 hqH hqu hqB hq11 hqLow hSelected
  · have hq10 : bareDegree G q = 10 := by omega
    have hq6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH hq10
    by_cases hqSpoke6 : spokes G H q = 6
    · exact rank_twelve_eleven_two_no_ten_six_high c hH hAlpha hSpokes huH hu11 hu2 hqH hq10 hqSpoke6
    · exact rank_twelve_eleven_two_external_ten_mid_spokes_requires_external_neighbor c hH hAlpha hSpokes
        huH hu11 hu2 hqH hqu hqB hq10 (by omega) (by omega) hSelected


#print axioms rank_twelve_eleven_two_independent_external_triple_deficit_three_grade_le_nine
end Erdos151.Order67
