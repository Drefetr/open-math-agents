import Order67ThirteenHighTwelveNoEightSixAGradeTenSeesD

/-! Six A highs exclude grade ten in the no-eight rank-twelve branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_six_a_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 6)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) : False := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let D := sixAHighNeighbors G H
  have hD6 : D.card = 6 := (rank_twelve_no_eight_six_a_six_high_neighbors c hH hAlpha hSpokes hA6).1
  have hSub : D ⊆ bareRow G p ∩ H := by
    intro z hz
    have hzH := (mem_filter.mp hz).1
    have hzPos := (mem_filter.mp hz).2
    have hNon : (A.filter (Bare G z)).Nonempty := card_pos.mp hzPos
    obtain ⟨v, hv⟩ := hNon
    have hvA := (mem_filter.mp hv).1
    have hzv := (mem_filter.mp hv).2
    have hvz : Bare G v z := ⟨hzv.1.symm, fun ⟨t, hvt, hzt⟩ => hzv.2 ⟨t, hzt, hvt⟩⟩
    have hvH := (mem_filter.mp hvA).1
    have ht := (mem_filter.mp hvA).2
    have hpz := rank_twelve_no_eight_six_a_grade_ten_sees_a_neighbors c hH hAlpha hSpokes hA6
      hpH hp10 hvH ht.1 ht.2 hzH hvz
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpz⟩, hzH⟩
  have hHigh := card_le_card hSub
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  have hp4 : spokes G H p ≤ 4 := by omega
  have hNon : A.Nonempty := card_pos.mp (by change A.card = 6 at hA6; omega)
  obtain ⟨v, hvA⟩ := hNon
  exact rank_twelve_no_eight_low_ten_with_a_impossible c hH hAlpha hSpokes hpH hp10 hp4
    (mem_filter.mp hvA).1 (mem_filter.mp hvA).2.1 (mem_filter.mp hvA).2.2

#print axioms rank_twelve_no_eight_six_a_no_grade_ten
end Erdos151.Order67
