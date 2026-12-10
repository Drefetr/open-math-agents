import Order67ThirteenHighTwelveElevenThreeTenFiveEleven

/-! Retained old spokes in the (10,5) eleven successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- Any eleven successor of the large omitted high retains at least three
old hub spokes, and therefore omits the hub. -/
theorem rank_twelve_eleven_three_one_new_high_large_omission_successor_retains_three
    {G : SimpleGraph (Fin 67)} {H J K : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hwGrade : 10 ≤ bareDegree G w)
    (hK : G.IsIndepSet K) (hStepK : OrdinaryEnlargementStep G (bareRow G w) K) :
    3 ≤ ((bareRow G u ∩ H) ∩ bareRow G w ∩ K).card ∧ u ∉ K := by
  let S := bareRow G u ∩ H
  let T := S ∩ bareRow G w
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hFour := rank_twelve_eleven_three_one_new_high_large_omission_has_four_old_contacts c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwH (ne_of_mem_erase hwW) hwB hwJ hwGrade
  have hEq : S.filter (Bare G w) = T := by
    ext x
    simp [S, T, bareRow, and_assoc]
  change 4 ≤ (S.filter (Bare G w)).card at hFour
  rw [hEq] at hFour
  have hLost : (T \ K).card ≤ 1 := by
    have hs : T \ K ⊆ bareRow G w \ K := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hs).trans hStepK.lost
  have hCards := card_sdiff_add_card_inter T K
  have hThree : 3 ≤ (T ∩ K).card := by omega
  constructor
  · exact hThree
  · intro huK
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (T ∩ K).card)
    have hxT := (mem_inter.mp hx).1
    have hxK := (mem_inter.mp hx).2
    have hxS := (mem_inter.mp hxT).1
    have hux := (mem_filter.mp (mem_inter.mp hxS).1).2.1
    exact hK huK hxK hux.ne hux

#print axioms rank_twelve_eleven_three_one_new_high_large_omission_successor_retains_three
end Erdos151.Order67
