import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourALowExclusive

/-! A low-spoke ten sees exactly the six highs outside itself and the six A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_no_eight_low_ten_six_a_high_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    bareRow G p ∩ H = (H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))).erase p ∧
    G.IsIndepSet ((H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))).erase p) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G p ∩ H
  let U := (H \ A).erase p
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  have hp4eq := hForced.1
  have hA6 : A.card = 6 := hForced.2
  have hpNotA : p ∉ A := by intro hpA; have hp9 := (mem_filter.mp hpA).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨ hpH, hpNotA ⟩
  have hSub : B ⊆ U := by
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
  have hU6 : U.card = 6 := by
    change ((H \ A).erase p).card = 6
    rw [card_erase_of_mem hpOut, card_sdiff_of_subset (filter_subset _ _), hH, hA6]
  have hB6 : B.card = 6 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change B.card + spokes G H p = bareDegree G p at hc
    omega
  have he : B = U := eq_of_subset_of_card_le hSub (by omega)
  have hBind : G.IsIndepSet B := (bare_row_independent p).mono (by
    intro z hz
    exact (mem_inter.mp hz).1)
  change B = U ∧ G.IsIndepSet U
  exact ⟨ he, he ▸ hBind ⟩

#print axioms rank_twelve_no_eight_low_ten_six_a_high_row
end Erdos151.Order67
