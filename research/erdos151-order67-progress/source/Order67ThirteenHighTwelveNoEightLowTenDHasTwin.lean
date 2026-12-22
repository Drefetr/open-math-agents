import Order67ThirteenHighTwelveNoEightLowTenDLocalTenExcess
import Order67ThirteenHighTwelveNoEightLowTenSixAHasTwin

/-! Each D has a distinct D with exactly the same two A neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_has_twin
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) :
    ∃ e ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p,
      e ≠ d ∧ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G e) =
        (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G d) := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let X := A.filter (Bare G d)
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hdS : d ∈ S := hd
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hdS).2).1
  have hTypes := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hX2 : X.card = 2 := (hTypes d hdS).2.2
  obtain ⟨a, haX⟩ := card_pos.mp (by omega : 0 < X.card)
  have haA : a ∈ A := (mem_filter.mp haX).1
  have had : Bare G a d := hSym d a (mem_filter.mp haX).2
  have haH := (mem_filter.mp haA).1
  have ha9 := (mem_filter.mp haA).2.1
  have ha7 := (mem_filter.mp haA).2.2
  obtain ⟨b, hbH, hba, hb9, hb7, hTwin⟩ := rank_twelve_no_eight_low_ten_six_a_has_twin
    c hH hAlpha hSpokes hpH hp10 hp4 haH ha9 ha7
  have hbA : b ∈ A := mem_filter.mpr ⟨hbH, hb9, hb7⟩
  have hdRowA : d ∈ bareRow G a ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, had⟩, hdH⟩
  have hdRowB : d ∈ bareRow G b ∩ H := hTwin.symm ▸ hdRowA
  have hbd := (mem_filter.mp (mem_inter.mp hdRowB).1).2
  have hbX : b ∈ X := mem_filter.mpr ⟨hbA, hSym b d hbd⟩
  have hXeq : X = {a,b} := by
    have hSub : ({a,b} : Finset (Fin 67)) ⊆ X := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      . exact haX
      . exact hbX
    have hPair : ({a,b} : Finset (Fin 67)).card = 2 := by simp [hba, Ne.symm hba]
    exact (eq_of_subset_of_card_le hSub (by omega)).symm
  let R := bareRow G a ∩ H
  have hR2 : R.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) a).1
    change R.card + spokes G H a = bareDegree G a at hc
    omega
  have hdR : d ∈ R := hdRowA
  have hNon : (R.erase d).Nonempty := card_pos.mp (by rw [card_erase_of_mem hdR, hR2]; omega)
  obtain ⟨e, heR⟩ := hNon
  have hed : e ≠ d := (mem_erase.mp heR).1
  have heRowA := (mem_erase.mp heR).2
  have heH := (mem_inter.mp heRowA).2
  have hae := (mem_filter.mp (mem_inter.mp heRowA).1).2
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hD := (rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d c hH hAlpha hSpokes
    hpH hp10 hp4 haH ha9 ha7 hJ hLocal hJ11 hWidth hKeep hRet hTotal).2 e heRowA
  have hep : e ≠ p := by intro he; subst e; omega
  have heA : e ∉ A := by intro he; have := (mem_filter.mp he).2.2; omega
  have heS : e ∈ S := mem_erase.mpr ⟨hep, mem_sdiff.mpr ⟨heH, heA⟩⟩
  have heRowB : e ∈ bareRow G b ∩ H := hTwin.symm ▸ heRowA
  have hbe := (mem_filter.mp (mem_inter.mp heRowB).1).2
  let Y := A.filter (Bare G e)
  have haY : a ∈ Y := mem_filter.mpr ⟨haA, hSym a e hae⟩
  have hbY : b ∈ Y := mem_filter.mpr ⟨hbA, hSym b e hbe⟩
  have hY2 : Y.card = 2 := (hTypes e heS).2.2
  have hXY : X ⊆ Y := by
    rw [hXeq]
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    . exact haY
    . exact hbY
  have hEq : Y = X := (eq_of_subset_of_card_le hXY (by omega)).symm
  exact ⟨e, heS, hed, hEq⟩

#print axioms rank_twelve_no_eight_low_ten_d_has_twin
end Erdos151.Order67
