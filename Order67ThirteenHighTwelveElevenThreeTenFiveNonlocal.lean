import Order67ThirteenHighTwelveElevenThreeTenFiveLocal

/-! The (10,5) survivor has a nonlocal bare ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_five_bare_row_not_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5) :
    ¬ OrdinaryLocal G (bareRow G w) := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let N := (J ∩ H) \ B
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  change N.card ≤ 1 at hNew
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hqCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  have hq9 : bareDegree G q ≤ 9 := by
    by_contra! hn
    by_cases he : bareDegree G q = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hqH he
      omega
    · have he10 : bareDegree G q = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH he10
      omega
  apply rank_twelve_ten_five_low_grade_spokes_bare_row_not_local c hw10 hw5
  intro x hx
  have hxH := (mem_inter.mp hx).2
  have hwx := (mem_filter.mp (mem_inter.mp hx).1).2
  have hxw : x ≠ w := Ne.symm hwx.1.ne
  have hxu : x ≠ u := by
    intro he
    subst x
    exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
  by_cases hxB : x ∈ B
  · exact rank_twelve_eleven_three_new_high_old_high_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hqJ hqH hqB hxH (mem_filter.mp hxB).2
  · by_cases hxJ : x ∈ J
    · have hxN : x ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxB⟩
      have he := (card_le_one.mp hNew) x hxN q hqN
      simpa [he] using hq9
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      have hm := rank_twelve_eleven_three_one_new_high_large_omission_misses_others c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ (by omega) hxW hxJ hxw
      exact False.elim (hm hwx.1)

#print axioms rank_twelve_eleven_three_one_new_high_ten_five_bare_row_not_local
end Erdos151.Order67
