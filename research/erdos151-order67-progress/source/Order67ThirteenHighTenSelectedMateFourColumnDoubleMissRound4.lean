import Order67ThirteenHighTenSelectedMateOneCutEraseRound4
/-! Four high columns cannot all avoid two of three bounded selected highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_four_columns_two_missed_three_selected_impossible_round4
    {S R : Finset (Fin 67)} {x z : Fin 67}
    (hS3 : S.card = 3) (hR4 : R.card = 4) (hRH : R ⊆ H)
    (hxS : x ∈ S) (hzS : z ∈ S) (hxz : x ≠ z)
    (hEach : ∀ r ∈ R, 1 ≤ bareContacts G S r)
    (hCap : ∀ a ∈ S, bareContacts G H a ≤ 3)
    (hxMiss : ∀ r ∈ R, ¬ G.Adj x r) (hzMiss : ∀ r ∈ R, ¬ G.Adj z r) : False := by
  let U := (S.erase x).erase z
  have hzSx : z ∈ S.erase x := mem_erase.mpr ⟨hxz.symm,hzS⟩
  have hU1 : U.card = 1 := by
    change ((S.erase x).erase z).card = 1
    rw [card_erase_of_mem hzSx,card_erase_of_mem hxS,hS3]
  have hCross (r : Fin 67) (hr : r ∈ R) : 1 ≤ bareContacts G U r := by
    have hxBare : ¬ Bare G r x := fun hh => hxMiss r hr hh.1.symm
    have hzBare : ¬ Bare G r z := fun hh => hzMiss r hr hh.1.symm
    have hX := thirteen_ten_erase_one_contact_exact_round4 (G := G) (q := r) hxS
    simp only [hxBare,if_false,add_zero] at hX
    have hZ := thirteen_ten_erase_one_contact_exact_round4 (G := G) (q := r) hzSx
    simp only [hzBare,if_false,add_zero] at hZ
    change bareContacts G (S.erase x) r = bareContacts G S r at hX
    change bareContacts G U r = bareContacts G (S.erase x) r at hZ
    have hh := hEach r hr
    omega
  have hLower := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) hCross
  have hComm := sum_bareContacts_comm (G := G) R U
  have hUpper : (∑ a ∈ U, bareContacts G R a) ≤ 3 := by
    have hh := sum_le_sum (s := U) (g := fun _ => (3 : ℕ)) (by
      intro a ha
      have haS := mem_of_mem_erase (mem_of_mem_erase ha)
      have hSub : R.filter (Bare G a) ⊆ H.filter (Bare G a) := by
        intro r hr
        exact mem_filter.mpr ⟨hRH (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
      have hc := card_le_card hSub
      change bareContacts G R a ≤ bareContacts G H a at hc
      exact hc.trans (hCap a haS))
    simpa [hU1] using hh
  simp [hR4] at hLower
  omega

#print axioms thirteen_ten_four_columns_two_missed_three_selected_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
