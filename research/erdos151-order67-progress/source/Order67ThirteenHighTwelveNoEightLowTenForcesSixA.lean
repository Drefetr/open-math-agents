import Order67ThirteenHighTwelveNoEightNineSevenTerminalTenProfile

/-! A low-spoke grade ten forces exactly six (9,7) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_spoke_ten_forces_six_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    spokes G H p = 4 ∧ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G p ∩ H
  have hA6 := rank_twelve_no_eight_nine_seven_at_least_six c hH hAlpha hSpokes hvH hv9 hv7
  change 6 ≤ A.card at hA6
  have hpNotA : p ∉ A := by
    intro hpA
    have hp9 := (mem_filter.mp hpA).2.1
    omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨ hpH, hpNotA ⟩
  have hSub : B ⊆ (H \ A).erase p := by
    intro z hz
    have hzB := (mem_inter.mp hz).1
    have hzH := (mem_inter.mp hz).2
    have hpz := (mem_filter.mp hzB).2
    have hzp : z ≠ p := hpz.1.ne.symm
    have hzA : z ∉ A := by
      intro hzA
      have hzType := (mem_filter.mp hzA).2
      exact rank_twelve_no_eight_nine_seven_no_ten_four_neighbor c hH hAlpha hSpokes
        hpH hp10 hp4 hzH hpz hzType.1 hzType.2
    exact mem_erase.mpr ⟨ hzp, mem_sdiff.mpr ⟨ hzH, hzA ⟩ ⟩
  have hCard := card_le_card hSub
  rw [card_erase_of_mem hpOut, card_sdiff_of_subset (filter_subset _ _), hH] at hCard
  change B.card ≤ 13 - A.card - 1 at hCard
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change B.card + spokes G H p = bareDegree G p at hCut
  change spokes G H p = 4 ∧ A.card = 6
  omega

#print axioms rank_twelve_no_eight_low_spoke_ten_forces_six_a
end Erdos151.Order67
