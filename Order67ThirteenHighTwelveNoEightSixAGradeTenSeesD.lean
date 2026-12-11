import Order67ThirteenHighTwelveNoEightSixATerminalOmitTen

/-! A grade-ten high sees every high neighbor of A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_six_a_grade_ten_sees_a_neighbors
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 6)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hzH : z ∈ H) (hvz : Bare G v z) : Bare G p z := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let B := bareRow G v ∩ H
  have hvA : v ∈ A := mem_filter.mpr ⟨hvH, hv9, hv7⟩
  have hAind := rank_twelve_no_eight_six_a_independent c hH hAlpha hSpokes hA6
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let T := J ∩ H
  let X := J ∩ A
  let Q := T \ X
  have hOmit := rank_twelve_no_eight_six_a_terminal_omits_grade_ten c hH hAlpha hSpokes hA6
    hpH hp10 hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal
  have hpv : p ≠ v := by intro he; subst p; omega
  have hSat := rank_twelve_no_eight_nine_seven_terminal_four_a_saturated c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hOmit.2
  have hpContact : bareContacts G T p = 2 := hSat.2.2.2.2 p (mem_sdiff.mpr ⟨hpH, hOmit.1⟩) hpv
  have hX4 : X.card = 4 := by
    have he : ((J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)) = X := by
      ext t; simp [X, A, and_assoc]
    rw [he] at hOmit
    exact hOmit.2
  have hB2 : B.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change B.card + spokes G H v = bareDegree G v at hc
    omega
  have hXsub : X ⊆ T := by
    intro t ht; exact mem_inter.mpr ⟨(mem_inter.mp ht).1, (mem_filter.mp (mem_inter.mp ht).2).1⟩
  have hQ2 : Q.card = 2 := by
    change (T \ X).card = 2
    rw [card_sdiff_of_subset hXsub, hX4]
    change T.card = 6 at hWidth
    omega
  have hBsub : B ⊆ Q := by
    intro t htB
    have htT : t ∈ T := mem_inter.mpr ⟨hKeep htB, (mem_inter.mp htB).2⟩
    have hvt := (mem_filter.mp (mem_inter.mp htB).1).2
    have htX : t ∉ X := by
      intro htX
      have htA := (mem_inter.mp htX).2
      exact (hAind (by simpa [A] using hvA) (by simpa [A] using htA) hvt.1.ne) hvt.1
    exact mem_sdiff.mpr ⟨htT, htX⟩
  have hBQ : B = Q := eq_of_subset_of_card_le hBsub (by omega)
  have hContactSub : T.filter (Bare G p) ⊆ Q := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hpt := (mem_filter.mp ht).2
    have htX : t ∉ X := by
      intro htX
      have htA := (mem_inter.mp htX).2
      have htType := (mem_filter.mp htA).2
      have htp : Bare G t p := ⟨hpt.1.symm, fun ⟨r, htr, hpr⟩ => hpt.2 ⟨r, hpr, htr⟩⟩
      have hpD := rank_twelve_no_eight_six_a_high_neighbors_are_d c hH hAlpha hSpokes hA6
        (mem_filter.mp htA).1 htType.1 htType.2 p (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, htp⟩, hpH⟩)
      omega
    exact mem_sdiff.mpr ⟨htT, htX⟩
  have hContactEq : T.filter (Bare G p) = Q := eq_of_subset_of_card_le hContactSub (by
    change Q.card ≤ bareContacts G T p
    omega)
  have hzB : z ∈ B := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvz⟩, hzH⟩
  have hzQ : z ∈ Q := hBQ ▸ hzB
  have hzFilter : z ∈ T.filter (Bare G p) := hContactEq.symm ▸ hzQ
  exact (mem_filter.mp hzFilter).2

#print axioms rank_twelve_no_eight_six_a_grade_ten_sees_a_neighbors
end Erdos151.Order67
