import Order67ThirteenHighTwelveNoEightTenSixThree

/-! A tight D successor selects all other D highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_ten_six_successor_selects_other_d
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hw10 : bareDegree G w = 10) (hw6 : spokes G H w = 6)
    (hI : G.IsIndepSet I) (hwI : w ∉ I)
    (hTypes : ∀ x ∈ I ∩ H, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6))
    (hTwo : ((I ∩ H).filter (fun x => spokes G H x = 6)).card = 2) :
    (H.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).erase w ⊆ I := by
  let P := H.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  let S := I ∩ H
  have hP3 : P.card = 3 := rank_twelve_no_eight_ten_six_forces_three_ten_six
    c hH hAlpha hSpokes hwH hw10 hw6
  have hwP : w ∈ P := mem_filter.mpr ⟨ hwH, hw10, hw6 ⟩
  have hSelected : (S ∩ P).card = 2 := by
    have he : S ∩ P = S.filter (fun x => spokes G H x = 6) := by
      ext x
      simp only [mem_inter, mem_filter, P]
      constructor
      · rintro ⟨ hxS, hxH, hx10, hx6 ⟩
        exact ⟨ hxS, hx6 ⟩
      · rintro ⟨ hxS, hx6 ⟩
        have hxH := (mem_inter.mp hxS).2
        have hx10 : bareDegree G x = 10 := by rcases hTypes x hxS with ha | hd <;> omega
        exact ⟨ hxS, hxH, hx10, hx6 ⟩
    rw [he]
    exact hTwo
  have hMissing : (P \ S).card = 1 := by
    have hc := card_sdiff_add_card_inter P S
    rw [inter_comm P S, hSelected, hP3] at hc
    omega
  have hwMissing : w ∈ P \ S := mem_sdiff.mpr ⟨ hwP, fun hx => hwI (mem_inter.mp hx).1 ⟩
  have he : P \ S = {w} := by
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hwMissing) ?_ |>.symm
    simp [hMissing]
  intro x hx
  have hxw := ne_of_mem_erase hx
  have hxP := mem_of_mem_erase hx
  have hxS : x ∈ S := by
    by_contra hn
    have hxMissing : x ∈ P \ S := mem_sdiff.mpr ⟨ hxP, hn ⟩
    rw [he] at hxMissing
    exact hxw (mem_singleton.mp hxMissing)
  exact (mem_inter.mp hxS).1

#print axioms rank_twelve_no_eight_ten_six_successor_selects_other_d
end Erdos151.Order67
