import Order67ThirteenHighTwelveNoEightThreePAComplementaryPair

/-! A selected paired ten missing A must see the singleton, which misses A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_a_selected_ten_forces_singleton
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T)
    (hwU : w ∈ H \ T) (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haFew : bareContacts G (H \ T) a ≤ 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hxU : x ∈ H \ T) (hxNe : x ≠ w) (hxI : x ∈ I) (hx10 : bareDegree G x = 10)
    (hxA : ¬ Bare G x a) : Bare G x w ∧ ¬ Bare G a w := by
  let U := H \ T
  let N := U.filter (Bare G x)
  let A := U.filter (Bare G a)
  have hxH := (mem_sdiff.mp hxU).1
  have hxProfile := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hI hI12
    x (mem_inter.mpr ⟨ hxI, hxH ⟩)
  have hxCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH hx10
  have hx5 : spokes G H x = 5 := by omega
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  change bareContacts G U x + bareContacts G T x = bareContacts G H x at hPart
  have hxCross := hCross x hxU hxNe
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hN3 : 3 ≤ N.card := by change 3 ≤ bareContacts G U x; omega
  have hA2 : A.card ≤ 2 := haFew
  have hSym : ∀ z t, Bare G z t → Bare G t z := by
    intro z t h
    exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
  have hSub : N.erase w ⊆ A := by
    intro y hy
    have hyNe := ne_of_mem_erase hy
    have hyN := mem_of_mem_erase hy
    have hyU := (mem_filter.mp hyN).1
    have hxy := (mem_filter.mp hyN).2
    have hya := rank_twelve_three_p_complementary_pair_sees_missed_anchor hT4 haT
      hxCross (hCross y hyU hyNe) hxA hxy
    exact mem_filter.mpr ⟨ hyU, hSym y a hya ⟩
  have hwN : w ∈ N := by
    by_contra hwN
    have he : N.erase w = N := by simp [hwN]
    rw [he] at hSub
    have hc := card_le_card hSub
    omega
  have hPaired : 2 ≤ (N.erase w).card := by rw [card_erase_of_mem hwN]; omega
  have hwA : w ∉ A := by
    intro hwA
    have hInsert : insert w (N.erase w) ⊆ A := insert_subset hwA hSub
    have hc := card_le_card hInsert
    rw [card_insert_of_notMem (by simp)] at hc
    omega
  have hwa : ¬ Bare G a w := fun haw => hwA (mem_filter.mpr ⟨ hwU, haw ⟩)
  exact ⟨ (mem_filter.mp hwN).2, hwa ⟩

#print axioms rank_twelve_three_p_a_selected_ten_forces_singleton
end Erdos151.Order67
