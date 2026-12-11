import Order67ThirteenHighTwelveNoEightLowTenNoABareEdge

/-! In the six-A low-ten branch, every A terminal retains two (9,6) high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G v ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v) :
    ((J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 4 ∧
    (∀ z ∈ bareRow G v ∩ H, bareDegree G z = 9 ∧ spokes G H z = 6) := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let B := bareRow G v ∩ H
  let X := J ∩ A
  let Q := (J ∩ H) \ X
  have hpNe : p ≠ v := by intro he; subst p; omega
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ G.IsIndepSet S at hRow
  have hB2 : B.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change B.card + spokes G H v = bareDegree G v at hc
    omega
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ r, hyr, hxr ⟩ => h.2 ⟨ r, hxr, hyr ⟩ ⟩
  have hBsubJ : B ⊆ J ∩ H := by
    intro z hz
    exact mem_inter.mpr ⟨ hKeep hz, (mem_inter.mp hz).2 ⟩
  have hBdisjA : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro z hzB hzA
    have hvz := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hzType := (mem_filter.mp hzA).2
    exact (rank_twelve_no_eight_low_ten_no_a_bare_edge c hH hAlpha hSpokes
      hpH hp10 hp4 hvH hv9 hv7 (mem_inter.mp hzB).2 hzType.1 hzType.2) hvz
  have hXsub : X ⊆ J ∩ H := by
    intro z hz
    exact mem_inter.mpr ⟨ (mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1 ⟩
  have hBX : Disjoint B X := hBdisjA.mono (Subset.rfl) inter_subset_right
  have hUnionSub : B ∪ X ⊆ J ∩ H := union_subset hBsubJ hXsub
  have hCard := card_le_card hUnionSub
  rw [card_union_of_disjoint hBX, hB2, hWidth] at hCard
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    hvH hJ hJ11 hWidth hRet hTotal
  have heX : (J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7) = X := by
    ext t
    simp [X, A, and_assoc]
  rw [heX] at hFour
  have hX4 : X.card = 4 := by omega
  have hFour' : ((J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 4 := by rw [heX, hX4]
  have hQ2 : Q.card = 2 := by
    change ((J ∩ H) \ X).card = 2
    rw [card_sdiff_of_subset hXsub, hX4, hWidth]
  have hBsubQ : B ⊆ Q := by
    intro z hz
    exact mem_sdiff.mpr ⟨ hBsubJ hz, fun hzX => (Finset.disjoint_left.mp hBX hz) hzX ⟩
  have hBQ : B = Q := eq_of_subset_of_card_le hBsubQ (by omega)
  have hProf := rank_twelve_no_eight_nine_seven_terminal_four_a_profile c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hFour'
  obtain ⟨ x, y, hxy, hPair, hCases ⟩ := hProf
  have hAeq : (J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7) = X := heX
  rw [hAeq] at hPair
  change Q = {x,y} at hPair
  have hxB : x ∈ B := by rw [hBQ, hPair]; simp
  have hyB : y ∈ B := by rw [hBQ, hPair]; simp
  have hHigh2 : ∀ z ∈ B, 2 ≤ (bareRow G z ∩ H).card := by
    intro z hz
    have hzOld := (mem_inter.mp hz).1
    have hzH := (mem_inter.mp hz).2
    have hvz := (mem_filter.mp hzOld).2
    have hzA : z ∉ A := fun hzA => (Finset.disjoint_left.mp hBdisjA hz) hzA
    have hzp : z ≠ p := by
      intro he
      subst z
      exact (rank_twelve_no_eight_nine_seven_no_ten_four_neighbor c hH hAlpha hSpokes
        hpH hp10 hp4 hvH (hSym v p hvz) hv9 hv7)
    have hzS : z ∈ S := mem_erase.mpr ⟨ hzp, mem_sdiff.mpr ⟨ hzH, hzA ⟩ ⟩
    have hpz : Bare G p z := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hzS)).1).2
    have hSub : ({p,v} : Finset (Fin 67)) ⊆ bareRow G z ∩ H := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with ht | ht
      . subst t
        exact mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hSym p z hpz ⟩, hpH ⟩
      . subst t
        exact mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hSym v z hvz ⟩, hvH ⟩
    have hc := card_le_card hSub
    have hpv : ({p,v} : Finset (Fin 67)).card = 2 := by simp [hpNe]
    omega
  have hxHigh := hHigh2 x hxB
  have hyHigh := hHigh2 y hyB
  have hxCut := (bare_row_cut (G := G) (H := H) x).1
  have hyCut := (bare_row_cut (G := G) (H := H) y).1
  have hDD : bareDegree G x = 9 ∧ spokes G H x = 6 ∧ bareDegree G y = 9 ∧ spokes G H y = 6 := by
    rcases hCases with hp | hp | hp
    . omega
    . omega
    . exact hp
  refine ⟨ hFour', ?_ ⟩
  intro z hz
  have hzQ : z ∈ Q := hBQ ▸ hz
  rw [hPair] at hzQ
  simp only [mem_insert, mem_singleton] at hzQ
  rcases hzQ with rfl | rfl
  . exact ⟨ hDD.1, hDD.2.1 ⟩
  . exact ⟨ hDD.2.2.1, hDD.2.2.2 ⟩

#print axioms rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d
end Erdos151.Order67
