import Order67ThirteenHighTwelveElevenThreeTenFiveRetained

/-! High-grade cap away from the hub and the unique large omission. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- In the one-new-high branch, the hub and the unique large omission are the
only highs that can have grade ten or more. -/
theorem rank_twelve_eleven_three_one_new_high_grade_le_nine_away_from_two
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hwGrade : 10 ≤ bareDegree G w)
    (hxH : x ∈ H) (hxu : x ≠ u) (hxw : x ≠ w) : bareDegree G x ≤ 9 := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let N := (J ∩ H) \ B
  let D := (W \ J).filter fun y => 10 ≤ bareDegree G y
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  change N.card ≤ 1 at hNew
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
  by_cases hxB : x ∈ B
  · exact rank_twelve_eleven_three_new_high_old_high_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hqJ hqH hqB hxH (mem_filter.mp hxB).2
  · by_cases hxJ : x ∈ J
    · have hxN : x ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxB⟩
      have he := (card_le_one.mp hNew) x hxN q hqN
      simpa [he] using hq9
    · by_contra! hxGrade
      have hUnique := rank_twelve_eleven_three_one_new_high_at_most_one_large_omission c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hNew hqJ hqH hqB
      change D.card ≤ 1 at hUnique
      have hwD : w ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwW, hwJ⟩, hwGrade⟩
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      have hxD : x ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxW, hxJ⟩, by omega⟩
      exact hxw ((card_le_one.mp hUnique) x hxD w hwD)

#print axioms rank_twelve_eleven_three_one_new_high_grade_le_nine_away_from_two
end Erdos151.Order67
