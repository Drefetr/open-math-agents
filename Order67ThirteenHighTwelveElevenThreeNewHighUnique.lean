import Order67ThirteenHighTwelveElevenThreeNewHighCounting

/-! Unique large omission in the (11,3) one-new-high branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- In the one-new-high branch, the unique omitted external high of grade at
least ten is nonadjacent to each other omitted external high. -/
theorem rank_twelve_eleven_three_one_new_high_large_omission_misses_others
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J) (hwGrade : 10 ≤ bareDegree G w)
    (hxW : x ∈ (H \ bareRow G u).erase u) (hxJ : x ∉ J) (hxw : x ≠ w) : ¬ G.Adj w x := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let O := W \ J
  let N := (J ∩ H) \ B
  let D := O.filter (fun y => 10 ≤ bareDegree G y)
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwW, hwJ⟩
  have hwD : w ∈ D := mem_filter.mpr ⟨hwO, hwGrade⟩
  have hUnique := rank_twelve_eleven_three_one_new_high_at_most_one_large_omission c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB
  change D.card ≤ 1 at hUnique
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  change N.card ≤ 1 at hNew
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hqCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  have hq9 : bareDegree G q ≤ 9 := by
    by_contra! hn
    by_cases hq11 : bareDegree G q = 11
    · have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hqH hq11
      omega
    · have hq10 : bareDegree G q = 10 := by omega
      have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH hq10
      omega
  have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
  have hxu := ne_of_mem_erase hxW
  have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
  have hProbe := rank_twelve_eleven_three_one_new_high_omitted_external_probe c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hxH hxu hxB hxJ
  obtain ⟨a, haBH, hxa, ha9, ha7⟩ := hProbe.1
  have haH := (mem_inter.mp haBH).2
  have hua := (mem_filter.mp (mem_inter.mp haBH).1).2
  have hax : Bare G a x := ⟨hxa.1.symm, fun ⟨z, haz, hxz⟩ => hxa.2 ⟨z, hxz, haz⟩⟩
  obtain ⟨T, hT3, hTind, hTsub, hContains, hGradeSum, _⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 haH hua ha9 ha7
  change T ⊆ W at hTsub
  have hxT : x ∈ T := hContains x (mem_erase.mpr ⟨hxu, mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, hax⟩, hxH⟩⟩)
  have hSome : ∃ y ∈ T, 10 ≤ bareDegree G y := by
    by_contra! hn
    have hs := sum_le_sum (s := T) (show ∀ y ∈ T, bareDegree G y ≤ 9 from by
      intro y hy
      have hh := hn y hy
      omega)
    rw [sum_const, smul_eq_mul, hT3] at hs
    omega
  obtain ⟨y, hyT, hyGrade⟩ := hSome
  have hyW := hTsub hyT
  have hyJ : y ∉ J := by
    intro hyJ
    have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
    have hyB := (mem_sdiff.mp (mem_of_mem_erase hyW)).2
    have hyN : y ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ, hyH⟩, hyB⟩
    have he := (card_le_one.mp hNew) y hyN q hqN
    rw [he] at hyGrade
    omega
  have hyD : y ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW, hyJ⟩, hyGrade⟩
  have he := (card_le_one.mp hUnique) y hyD w hwD
  have hwT : w ∈ T := he ▸ hyT
  intro hwx
  exact hTind hwT hxT (Ne.symm hxw) hwx

#print axioms rank_twelve_eleven_three_one_new_high_large_omission_misses_others
end Erdos151.Order67
