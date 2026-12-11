import Order67ThirteenHighTwelveNoEightAdjacentTenExclusiveBudget

/-! No A high has two distinct P high neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_a_no_two_grade_ten_neighbors
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hvp : Bare G v p) (hvr : Bare G v r) : False := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hpJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvp⟩, hpH⟩)
  have hrJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvr⟩, hrH⟩)
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hv9 hv7).2
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,r} : Finset (Fin 67))) (t := J ∩ H)
    (f := fun z => 7 - spokes G H z)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        . exact mem_inter.mpr ⟨hpJ, hpH⟩
        . exact mem_inter.mpr ⟨hrJ, hrH⟩)
    (by intros; omega)
  simp [hpr, hp5, hr5] at hPair
  omega

#print axioms rank_twelve_no_eight_a_no_two_grade_ten_neighbors
end Erdos151.Order67
