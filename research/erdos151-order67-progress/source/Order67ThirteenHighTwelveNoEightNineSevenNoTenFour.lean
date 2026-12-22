import Order67ThirteenHighTwelveNoEightMarkedFourFinish

/-! A seven-spoke grade-nine high cannot see a degree-ten high with at most four spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_seven_no_ten_four_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u ≤ 4)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) : False := by
  obtain ⟨ I, hI, hLocal, hI10, hWidth, huI, hu4eq, hThree, hP5, hA, hCross ⟩ :=
    rank_twelve_no_eight_nine_seven_ten_marked_four c hH hAlpha hSpokes
      huH hu10 hu4 hvH huv hv9 hv7
  let T := I ∩ H
  have hTH : T ⊆ H := inter_subset_right
  have hTind : G.IsIndepSet T := by
    intro x hx y hy hxy
    exact hI (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
  have huT : u ∈ T := mem_inter.mpr ⟨ huI, huH ⟩
  have hCrossT : ∀ y ∈ H \ T, bareContacts G T y = 2 := by
    intro y hy
    have hyH := (mem_sdiff.mp hy).1
    have hyT := (mem_sdiff.mp hy).2
    have hyI : y ∉ I := fun hyI => hyT (mem_inter.mpr ⟨ hyI, hyH ⟩)
    exact hCross y (mem_sdiff.mpr ⟨ hyH, hyI ⟩)
  exact rank_twelve_no_eight_marked_four_impossible c hH hAlpha hSpokes
    hTH hTind hWidth huT hu10 hu4eq hThree hP5 hA hCrossT

#print axioms rank_twelve_no_eight_nine_seven_no_ten_four_neighbor
end Erdos151.Order67
