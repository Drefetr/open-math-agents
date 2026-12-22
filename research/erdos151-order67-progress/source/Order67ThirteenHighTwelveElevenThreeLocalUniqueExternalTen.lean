import Order67ThirteenHighTwelveElevenThreeLocalUniqueFourNines

/-! The unique hub forces an external grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_has_external_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10) :
    ∃ w ∈ (H \ bareRow G u).erase u, bareDegree G w = 10 ∧ spokes G H w ≤ 6 := by
  obtain ⟨ v, hv, hv9, hv7 ⟩ := rank_twelve_eleven_three_unique_hub_has_old_nine_seven
    c hH hAlpha hSpokes huH hu11 hu3 hUnique
  obtain ⟨ T, hT3, hInd, hSub, hKeep, hSum, hDelta ⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2 hv9 hv7
  have hSome : ∃ w ∈ T, bareDegree G w = 10 := by
    by_contra hn
    push_neg at hn
    have hEach : ∀ w ∈ T, bareDegree G w ≤ 9 := by
      intro w hw
      have hwW := hSub hw
      have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
      have hwu := ne_of_mem_erase hwW
      have hc := hUnique w hwH hwu
      have hne := hn w hw
      omega
    have hh := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hT3] at hh
    omega
  obtain ⟨ w, hwT, hw10 ⟩ := hSome
  have hwW := hSub hwT
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  exact ⟨ w, hwW, hw10, rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH hw10 ⟩

#print axioms rank_twelve_eleven_three_unique_hub_has_external_ten
end Erdos151.Order67
