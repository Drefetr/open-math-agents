import Order67ThirteenHighTwelveNoEightAGradeTenSevenToNine

/-! Every P has at least two A neighbors when there are nine A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    2 ≤ ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (Bare G p)).card := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let O := H \ A
  have hAsub : A ⊆ H := filter_subset _ _
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hpO : p ∈ O := mem_sdiff.mpr ⟨hpH, hpA⟩
  have hA9' : A.card = 9 := hA9
  have hO4 : O.card = 4 := by rw [card_sdiff_of_subset hAsub, hH, hA9']
  have hExt : bareContacts G O p ≤ 3 := by
    have hSub : O.filter (Bare G p) ⊆ O.erase p := by
      intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm, (mem_filter.mp hx).1⟩
    have hc := card_le_card hSub
    rw [card_erase_of_mem hpO, hO4] at hc
    exact hc
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hHigh : bareContacts G H p = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    have he : bareContacts G H p = (bareRow G p ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hPart := bareContacts_partition (G := G) (I := H) (H := A) p
  rw [inter_eq_right.mpr hAsub] at hPart
  change 2 ≤ bareContacts G A p
  change bareContacts G O p + bareContacts G A p = bareContacts G H p at hPart
  omega

#print axioms rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors
end Erdos151.Order67
