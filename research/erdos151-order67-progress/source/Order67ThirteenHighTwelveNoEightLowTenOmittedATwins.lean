import Order67ThirteenHighTwelveNoEightLowTenSixAAllD

/-! The two A highs omitted by a terminal have identical high rows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_omitted_a_have_same_high_row
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu7 : spokes G H u = 7) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G v ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v) :
    bareRow G u ∩ H = bareRow G v ∩ H := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let S := (H \ A).erase p
  let B := bareRow G v ∩ H
  let C := bareRow G u ∩ H
  let X := J ∩ A
  let Y := J ∩ S
  have hvA : v ∈ A := mem_filter.mpr ⟨ hvH, hv9, hv7 ⟩
  have huA : u ∈ A := mem_filter.mpr ⟨ huH, hu9, hu7 ⟩
  have hpNe : p ≠ v := by intro he; subst p; omega
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ G.IsIndepSet S at hRow
  have hD := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  change ∀ s ∈ S, bareDegree G s = 9 ∧ spokes G H s = 6 ∧ bareContacts G A s = 2 at hD
  have hTerminal := rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal
  have hSat := rank_twelve_no_eight_nine_seven_terminal_four_a_saturated c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hTerminal.1
  have hpJ : p ∉ J := by
    intro hpJ
    have ht := single_le_sum (s := J ∩ H) (f := fun t => 7 - spokes G H t)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ hpJ, hpH ⟩)
    have hd := hSat.1
    omega
  have hX4 : X.card = 4 := by
    have he : (J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7) = X := by
      ext t
      simp [X, A, and_assoc]
    rw [he] at hTerminal
    exact hTerminal.1
  have hB2 : B.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change B.card + spokes G H v = bareDegree G v at hc
    omega
  have hC2 : C.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change C.card + spokes G H u = bareDegree G u at hc
    omega
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ r, hyr, hxr ⟩ => h.2 ⟨ r, hxr, hyr ⟩ ⟩
  have hToS : ∀ t ∈ A, ∀ z ∈ bareRow G t ∩ H, z ∈ S := by
    intro t ht z hz
    have htH := (mem_filter.mp ht).1
    have htType := (mem_filter.mp ht).2
    have hzH := (mem_inter.mp hz).2
    have htz := (mem_filter.mp (mem_inter.mp hz).1).2
    have hzA : z ∉ A := by
      intro hzA
      have hzType := (mem_filter.mp hzA).2
      exact (rank_twelve_no_eight_low_ten_no_a_bare_edge c hH hAlpha hSpokes
        hpH hp10 hp4 htH htType.1 htType.2 hzH hzType.1 hzType.2) htz
    have hzp : z ≠ p := by
      intro he
      subst z
      exact rank_twelve_no_eight_nine_seven_no_ten_four_neighbor c hH hAlpha hSpokes
        hpH hp10 hp4 htH (hSym t p htz) htType.1 htType.2
    exact mem_erase.mpr ⟨ hzp, mem_sdiff.mpr ⟨ hzH, hzA ⟩ ⟩
  have hBsubS : B ⊆ S := hToS v hvA
  have hCsubS : C ⊆ S := hToS u huA
  have hBsubY : B ⊆ Y := by
    intro z hz
    exact mem_inter.mpr ⟨ hKeep hz, hBsubS hz ⟩
  have hSH : S ⊆ H := fun z hz => (mem_sdiff.mp (mem_of_mem_erase hz)).1
  have hUnion : X ∪ Y = J ∩ H := by
    ext z
    simp only [X, Y, S, A, mem_union, mem_inter, mem_erase, mem_sdiff, mem_filter]
    constructor
    . intro hz
      rcases hz with h | h
      . exact ⟨ h.1, h.2.1 ⟩
      . exact ⟨ h.1, h.2.2.1 ⟩
    . intro hz
      by_cases he : bareDegree G z = 9 ∧ spokes G H z = 7
      . exact Or.inl ⟨ hz.1, hz.2, he ⟩
      . have hzp : z ≠ p := by intro eq; subst z; exact hpJ hz.1
        exact Or.inr ⟨ hz.1, hzp, hz.2, fun ha => he ha.2 ⟩
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hzX hzY
    exact (mem_sdiff.mp (mem_of_mem_erase (mem_inter.mp hzY).2)).2 (mem_inter.mp hzX).2
  have hc := card_union_of_disjoint hXY
  rw [hUnion, hWidth, hX4] at hc
  have hY2 : Y.card = 2 := by omega
  have hBeq : B = Y := eq_of_subset_of_card_le hBsubY (by omega)
  have hCsubB : C ⊆ B := by
    intro d hdC
    have hdS := hCsubS hdC
    by_contra hdB
    have hdJ : d ∉ J := by
      intro hdJ
      have hdY : d ∈ Y := mem_inter.mpr ⟨ hdJ, hdS ⟩
      exact hdB (hBeq.symm ▸ hdY)
    have hdH := hSH hdS
    have hdv : d ≠ v := by
      intro he
      subst d
      exact (mem_sdiff.mp (mem_of_mem_erase hdS)).2 hvA
    have hHigh2 := hSat.2.2.2.2 d (mem_sdiff.mpr ⟨ hdH, hdJ ⟩) hdv
    have hContactSub : (J ∩ H).filter (Bare G d) ⊆ (A.filter (Bare G d)).erase u := by
      intro z hz
      have hzJH := (mem_filter.mp hz).1
      have hdz := (mem_filter.mp hz).2
      have hzUnion : z ∈ X ∪ Y := hUnion.symm ▸ hzJH
      rcases mem_union.mp hzUnion with hzX | hzY
      . have hzA := (mem_inter.mp hzX).2
        have hzu : z ≠ u := by intro he; subst z; exact huJ (mem_inter.mp hzX).1
        exact mem_erase.mpr ⟨ hzu, mem_filter.mpr ⟨ hzA, hdz ⟩ ⟩
      . exact False.elim ((hRow.2 hdS (mem_inter.mp hzY).2 hdz.1.ne) hdz.1)
    have hdu : Bare G d u := hSym u d ((mem_filter.mp (mem_inter.mp hdC).1).2)
    have huRow : u ∈ A.filter (Bare G d) := mem_filter.mpr ⟨ huA, hdu ⟩
    have hdc := (hD d hdS).2.2
    have hBound := card_le_card hContactSub
    rw [card_erase_of_mem huRow] at hBound
    change bareContacts G (J ∩ H) d ≤ bareContacts G A d - 1 at hBound
    omega
  have hEq : C = B := eq_of_subset_of_card_le hCsubB (by omega)
  exact hEq

#print axioms rank_twelve_no_eight_low_ten_omitted_a_have_same_high_row
end Erdos151.Order67
