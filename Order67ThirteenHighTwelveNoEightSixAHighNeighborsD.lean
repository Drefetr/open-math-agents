import Order67ThirteenHighTwelveNoEightSixAHasTwin

/-! Every high spoke of a six-A vertex has type (9,6). -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_six_a_high_neighbors_are_d
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∀ z ∈ bareRow G v ∩ H, bareDegree G z = 9 ∧ spokes G H z = 6 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G v ∩ H
  have hvA : v ∈ A := mem_filter.mpr ⟨hvH, hv9, hv7⟩
  have hAind := rank_twelve_no_eight_six_a_independent c hH hAlpha hSpokes hA6
  obtain ⟨u, huH, huv, hu9, hu7, hTwin⟩ := rank_twelve_no_eight_six_a_has_twin c hH hAlpha hSpokes hA6 hvH hv9 hv7
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let T := J ∩ H
  let X := J ∩ A
  let Q := T \ X
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes hvH hJ hJ11 hWidth hRet hTotal
  have hEq : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = X := by
    ext z; simp [X, A, and_assoc]
  rw [hEq] at hFour
  have hB2 : B.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change B.card + spokes G H v = bareDegree G v at hc
    omega
  have hBsub : B ⊆ Q := by
    intro z hzB
    have hzT : z ∈ T := mem_inter.mpr ⟨hKeep hzB, (mem_inter.mp hzB).2⟩
    have hvz := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hzX : z ∉ X := by
      intro hzX
      have hzA := (mem_inter.mp hzX).2
      exact (hAind (by simpa [A] using hvA) (by simpa [A] using hzA) hvz.1.ne) hvz.1
    exact mem_sdiff.mpr ⟨hzT, hzX⟩
  have hXsub : X ⊆ T := by
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1⟩
  have hQcard : Q.card ≤ 2 := by
    change (T \ X).card ≤ 2
    rw [card_sdiff_of_subset hXsub]
    change T.card = 6 at hWidth
    omega
  have hX4 : X.card = 4 := by
    have hQexact : Q.card = T.card - X.card := card_sdiff_of_subset hXsub
    have hc := card_le_card hBsub
    change T.card = 6 at hWidth
    omega
  have hFour' : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := by rw [hEq, hX4]
  have hQ2 : Q.card = 2 := by have hc := card_le_card hBsub; omega
  have hBQ : B = Q := eq_of_subset_of_card_le hBsub (by omega)
  obtain ⟨x, y, hxy, hPair, hCases⟩ := rank_twelve_no_eight_nine_seven_terminal_four_a_profile c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hFour'
  rw [hEq] at hPair
  change Q = {x,y} at hPair
  have hxB : x ∈ B := by rw [hBQ, hPair]; simp
  have hyB : y ∈ B := by rw [hBQ, hPair]; simp
  have hHigh2 : ∀ z ∈ B, 2 ≤ (bareRow G z ∩ H).card := by
    intro z hz
    have hzH := (mem_inter.mp hz).2
    have hvz := (mem_filter.mp (mem_inter.mp hz).1).2
    have huzRow : z ∈ bareRow G u ∩ H := hTwin.symm ▸ hz
    have huz := (mem_filter.mp (mem_inter.mp huzRow).1).2
    have hSym : ∀ x y, Bare G x y → Bare G y x := by
      intro x y h; exact ⟨h.1.symm, fun ⟨t, hyt, hxt⟩ => h.2 ⟨t, hxt, hyt⟩⟩
    have hSub : ({v,u} : Finset (Fin 67)) ⊆ bareRow G z ∩ H := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with ht | ht
      . subst t
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym v z hvz⟩, hvH⟩
      . subst t
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym u z huz⟩, huH⟩
    have hc := card_le_card hSub
    have hPairCard : ({v,u} : Finset (Fin 67)).card = 2 := by simp [huv, Ne.symm huv]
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
  intro z hz
  have hzQ : z ∈ Q := hBQ ▸ hz
  rw [hPair] at hzQ
  simp only [mem_insert, mem_singleton] at hzQ
  rcases hzQ with rfl | rfl
  . exact ⟨hDD.1, hDD.2.1⟩
  . exact ⟨hDD.2.2.1, hDD.2.2.2⟩

#print axioms rank_twelve_no_eight_six_a_high_neighbors_are_d
end Erdos151.Order67
