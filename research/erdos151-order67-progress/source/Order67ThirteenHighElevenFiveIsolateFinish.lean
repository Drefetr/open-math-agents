import Order67ThirteenHighElevenFiveNoLocalFourSpoke

/-! Close the isolated five-eight-spoke branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open Classical

/-- No high can have exact profile (10,4) in the five-isolate branch: its
bare ten is nonlocal and every one-step maximum successor is impossible. -/
theorem rank_eleven_five_eights_no_ten_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4) : False := by
  let B := ManyHigh.bareRow G p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    exact rank_eleven_five_eights_bare_ten_four_spokes_not_local
      c hH hAlpha hMany hpH hp10 hp4 hLocal
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  exact rank_eleven_five_eights_ten_anchor_successor_impossible
    c hH hAlpha hMany hpH hp10 hp4 hJ hJ11 hChain

/-- Five isolated eight-spoke highs are impossible. Their exact isolate
terminal has two ordinary highs of profile (10,4), excluded above. -/
theorem rank_eleven_five_eights_isolate_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) u)
    (hWidth : (I ∩ H).card ≤ 6) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := (I ∩ H) \ U
  have hExact := rank_eleven_five_eights_isolate_terminal_two_exact_ten_four
    c hH hAlpha hMany huH hu8 hI hI11 hRet hWidth
  have hFour := rank_eleven_five_eights_isolate_terminal_selects_four
    c hH hAlpha hMany huH hu8 hI hI11 hRet hWidth
  have hWidthExact := rank_eleven_five_eights_isolate_terminal_exact_width
    c hH hAlpha hMany huH hu8 hI hI11 hRet hWidth
  have hXcard : X.card = 2 := by
    have hPart := card_sdiff_add_card_inter (I ∩ H) U
    have hTset : (I ∩ H) ∩ U = I ∩ U := by ext x; simp [U, and_assoc]
    rw [hTset, hWidthExact.1] at hPart
    have hSelected : (I ∩ U).card = 4 := by simpa [U] using hFour
    rw [hSelected] at hPart
    change X.card + 4 = 6 at hPart
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [hXcard]; decide : 0 < X.card)
  have hxExact := hExact x hx
  exact rank_eleven_five_eights_no_ten_four c hH hAlpha hMany
    (mem_inter.mp (mem_sdiff.mp hx).1).2 hxExact.1 hxExact.2

#print axioms rank_eleven_five_eights_no_ten_four
#print axioms rank_eleven_five_eights_isolate_terminal_impossible

end Erdos151.Order67
