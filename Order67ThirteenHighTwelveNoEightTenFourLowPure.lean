import Order67ThirteenHighTwelveNoEightFourLowEleven

/-! A (10,4) high has only bare ordinary low neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_no_eight_ten_four_low_neighbors_bare
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hwH : w ∈ H) (hw10 : bareDegree G w = 10) (hw4 : spokes G H w = 4)
    (hzLow : z ∉ H) (hwz : G.Adj w z) : Bare G w z := by
  by_contra hNot
  let C := bareRow G w
  let I := insert z C
  have hC : G.IsIndepSet C := bare_row_independent w
  have hzC : z ∉ C := fun hzC => hNot (mem_filter.mp hzC).2
  have hMiss : ∀ x ∈ C, ¬ G.Adj z x := by
    intro x hx hzx
    have hwx := (mem_filter.mp hx).2
    exact hwx.2 ⟨ z, hwz.symm, hzx ⟩
  have hI : G.IsIndepSet I := indep_insert_of_misses hC hMiss
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hI11 : I.card = 11 := by change (insert z C).card = 11; rw [card_insert_of_notMem hzC, hC10]
  have hC6 : (C ∩ H).card = 6 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hc
    omega
  have hWidth : (I ∩ H).card ≤ 6 := by
    have he : I ∩ H = C ∩ H := by
      ext x
      simp only [I, mem_inter, mem_insert]
      constructor
      · rintro ⟨ (rfl | hx), hxH ⟩
        · exact False.elim (hzLow hxH)
        · exact ⟨ hx, hxH ⟩
      · rintro ⟨ hx, hxH ⟩
        exact ⟨ Or.inr hx, hxH ⟩
    rw [he, hC6]
  have hOld : bareContacts G (C \ H) w = 4 := by
    have he : bareContacts G (C \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hSubLow : C \ H ⊆ I \ H := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hLowContact := card_le_card (filter_subset_filter (Bare G w) hSubLow)
  change bareContacts G (C \ H) w ≤ bareContacts G (I \ H) w at hLowContact
  have hContact := card_le_card (filter_subset_filter (Bare G w) (subset_insert z C))
  change bareContacts G C w ≤ bareContacts G I w at hContact
  exact rank_twelve_no_eight_no_eleven_six_high_four_low_ten_total c hH hAlpha hSpokes
    hwH hI hI11 hWidth (by omega) (by omega)

#print axioms rank_twelve_no_eight_ten_four_low_neighbors_bare
end Erdos151.Order67
