import Order67ThirteenHighTwelveNoEightSixANoGradeTen

/-! With A and grade ten, there are at least seven A and grade ten has five low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_a_grade_ten_at_least_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    7 ≤ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ∧ spokes G H p = 5 := by
  have hSix := rank_twelve_no_eight_nine_seven_at_least_six c hH hAlpha hSpokes hvH hv9 hv7
  have hNotSix : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ≠ 6 := by
    intro he
    exact rank_twelve_no_eight_six_a_no_grade_ten c hH hAlpha hSpokes he hpH hp10
  have hCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
  have hLow : 5 ≤ spokes G H p := by
    by_contra hn
    exact rank_twelve_no_eight_low_ten_with_a_impossible c hH hAlpha hSpokes hpH hp10 (by omega) hvH hv9 hv7
  exact ⟨by omega, by omega⟩

open Classical in
theorem rank_twelve_no_eight_a_grade_ten_no_a_neighbor_forces_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hNo : ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G p x) :
    (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 7 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G p ∩ H
  let U := (H \ A).erase p
  have hBounds := rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7
  have hB5 : B.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change B.card + spokes G H p = bareDegree G p at hc
    omega
  have hpNotA : p ∉ A := by intro hpA; have := (mem_filter.mp hpA).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hBsub : B ⊆ U := by
    intro x hx
    have hxBare := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    have hxp : x ≠ p := hxBare.1.ne.symm
    have hxA : x ∉ A := fun hxA => (hNo x hxA) hxBare
    exact mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
  have hc := card_le_card hBsub
  have hAsub : A ⊆ H := filter_subset _ _
  have hUcard : U.card = H.card - A.card - 1 := by
    change ((H \ A).erase p).card = _
    rw [card_erase_of_mem hpOut, card_sdiff_of_subset hAsub]
  change A.card = 7
  have hA7 : 7 ≤ A.card := hBounds.1
  omega

#print axioms rank_twelve_no_eight_a_grade_ten_at_least_seven
#print axioms rank_twelve_no_eight_a_grade_ten_no_a_neighbor_forces_seven
end Erdos151.Order67
