import Order67ThirteenHighTwelveNoEightTenSixOnlyOmitted

/-! Any (10,6) high forces exactly three such highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_six_forces_three_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hw10 : bareDegree G w = 10) (hw6 : spokes G H w = 6) :
    (H.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card = 3 := by
  let A := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  let P := H.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  have hAsub : A ⊆ H := filter_subset _ _
  have hPsub : P ⊆ H := filter_subset _ _
  have hDisj : Disjoint A P := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxP
    have ha := (mem_filter.mp hxA).2.1
    have hp := (mem_filter.mp hxP).2.1
    omega
  have hwP : w ∈ P := mem_filter.mpr ⟨ hwH, hw10, hw6 ⟩
  obtain ⟨ I, hI, hLocal, hI11, hI6, hKeep, hRet, hTotal, hTypes, hTwo ⟩ :=
    rank_twelve_no_eight_ten_six_successor c hH hAlpha hSpokes hwH hw10 hw6
  let S := I ∩ H
  have hSsub : S ⊆ H := inter_subset_right
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hwS : w ∉ S := fun hx => hwI (mem_inter.mp hx).1
  have hAdegree : ∀ a ∈ A, bareContacts G H a ≤ 2 := by
    intro a ha
    have hp := (mem_filter.mp ha).2
    have hc := (bare_row_cut (G := G) (H := H) a).1
    have he := (bare_row_cut (G := G) (H := H) a).2
    omega
  have hPdegree : ∀ p ∈ P, bareContacts G H p = 4 := by
    intro p hp
    have hpP := (mem_filter.mp hp).2
    have hc := (bare_row_cut (G := G) (H := H) p).1
    have he := (bare_row_cut (G := G) (H := H) p).2
    omega
  have hPtypes : ∀ p ∈ P, H.filter (Bare G p) ⊆ A ∪ P := by
    intro p hp x hx
    have hpH := (mem_filter.mp hp).1
    have hpP := (mem_filter.mp hp).2
    have hNbr := rank_twelve_no_eight_ten_six_high_neighbor_types c hH hAlpha hSpokes hpH hpP.1 hpP.2
    have hxH := (mem_filter.mp hx).1
    have hpx := (mem_filter.mp hx).2
    have hxR : x ∈ bareRow G p ∩ H := mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hpx ⟩, hxH ⟩
    rcases hNbr.1 x hxR with ha | hd
    · exact mem_union_left _ (mem_filter.mpr ⟨ hxH, ha ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ hxH, hd ⟩)
  have hPneighbors : ∀ p ∈ P, 2 ≤ bareContacts G A p := by
    intro p hp
    have hpH := (mem_filter.mp hp).1
    have hpP := (mem_filter.mp hp).2
    have hNbr := rank_twelve_no_eight_ten_six_high_neighbor_types c hH hAlpha hSpokes hpH hpP.1 hpP.2
    have hs : (bareRow G p ∩ H).filter (fun x => spokes G H x = 7) ⊆ A.filter (Bare G p) := by
      intro x hx
      have hxR := (mem_filter.mp hx).1
      have hx7 := (mem_filter.mp hx).2
      have hxH := (mem_inter.mp hxR).2
      have hpx := (mem_filter.mp (mem_inter.mp hxR).1).2
      have hx9 : bareDegree G x = 9 := by rcases hNbr.1 x hxR with ha | hd <;> omega
      exact mem_filter.mpr ⟨ mem_filter.mpr ⟨ hxH, hx9, hx7 ⟩, hpx ⟩
    have hh := card_le_card hs
    change _ ≤ bareContacts G A p at hh
    omega
  have hSelectedP : (S ∩ P).card = 2 := by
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
  have hSelectedA : (S ∩ A).card = 4 := by
    have hSplit := card_filter_add_card_filter_not (s := S) (fun x => spokes G H x = 6)
    have heD : S.filter (fun x => spokes G H x = 6) = S ∩ P := by
      ext x
      simp only [mem_inter, mem_filter, P]
      constructor
      · rintro ⟨ hxS, hx6 ⟩
        have hx10 : bareDegree G x = 10 := by rcases hTypes x hxS with ha | hd <;> omega
        exact ⟨ hxS, (mem_inter.mp hxS).2, hx10, hx6 ⟩
      · rintro ⟨ hxS, _, _, hx6 ⟩
        exact ⟨ hxS, hx6 ⟩
    have heA : S.filter (fun x => ¬ spokes G H x = 6) = S ∩ A := by
      ext x
      simp only [mem_inter, mem_filter, A]
      constructor
      · rintro ⟨ hxS, hn ⟩
        rcases hTypes x hxS with ha | hd
        · exact ⟨ hxS, (mem_inter.mp hxS).2, ha ⟩
        · exact False.elim (hn hd.2)
      · rintro ⟨ hxS, _, _, hx7 ⟩
        exact ⟨ hxS, by omega ⟩
    rw [heD, heA, hSelectedP] at hSplit
    change S.card = 6 at hI6
    omega
  have hCross : ∀ y ∈ H \ S, y ≠ w → bareContacts G S y = 2 := by
    intro y hy hyw
    have hyH := (mem_sdiff.mp hy).1
    have hyS := (mem_sdiff.mp hy).2
    have hyI : y ∉ I := fun hyI => hyS (mem_inter.mpr ⟨ hyI, hyH ⟩)
    exact rank_twelve_no_eight_ten_six_successor_omitted_high_contacts c hH hAlpha hSpokes
      hwH hI hLocal hI11 hI6 hRet hTotal hTypes hTwo hyH hyI hyw
  have hO4 := rank_twelve_tight_d_terminal_omitted_d_le_four
    hAsub hPsub hSsub hDisj hwP hwS hAdegree hPneighbors hSelectedA hCross
  have hKeepW : ∀ x ∈ H, Bare G w x → x ∈ S := by
    intro x hxH hwx
    exact mem_inter.mpr ⟨ hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hwx ⟩, hxH ⟩), hxH ⟩
  have hOnly := rank_twelve_tight_d_terminal_only_one_omitted
    hAsub hPsub hSsub hDisj hwP hwS hO4 hAdegree hPdegree hPtypes hKeepW hCross
  have hPart := card_sdiff_add_card_inter P S
  rw [hOnly, card_singleton, inter_comm P S, hSelectedP] at hPart
  change P.card = 3
  omega

#print axioms rank_twelve_no_eight_ten_six_forces_three_ten_six
end Erdos151.Order67
