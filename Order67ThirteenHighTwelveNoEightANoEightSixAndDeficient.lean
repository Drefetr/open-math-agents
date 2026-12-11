import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourAProfile
import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourA

/-! A high of type (8,6) and another deficient high share no A bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_a_no_eight_six_and_other_deficient_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a q r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hqH : q ∈ H) (hq8 : bareDegree G q = 8) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr6 : spokes G H r ≤ 6) (hqr : q ≠ r)
    (haq : Bare G a q) (har : Bare G a r) : False := by
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hqJ : q ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,haq⟩,hqH⟩)
  have hrJ : r ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,har⟩,hrH⟩)
  let T := J ∩ H
  let A := T.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := T \ A
  have hqT : q ∈ T := mem_inter.mpr ⟨hqJ,hqH⟩
  have hrT : r ∈ T := mem_inter.mpr ⟨hrJ,hrH⟩
  have hqQ : q ∈ Q := by
    refine mem_sdiff.mpr ⟨hqT, ?_⟩
    intro hqA
    have := (mem_filter.mp hqA).2.1
    omega
  have hrQ : r ∈ Q := by
    refine mem_sdiff.mpr ⟨hrT, ?_⟩
    intro hrA
    have := (mem_filter.mp hrA).2.2
    omega
  have hQ2 : 2 ≤ Q.card := by
    have hc := card_le_card (show ({q,r} : Finset (Fin 67)) ⊆ Q from by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      . exact hqQ
      . exact hrQ)
    simpa [hqr] using hc
  have hA4lower := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes haH hJ hJ11 hWidth hRet hTotal
  change 4 ≤ A.card at hA4lower
  have hPartition : Q.card + A.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hA4 : A.card = 4 := by change T.card = 6 at hWidth; omega
  have hFour : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := hA4
  obtain ⟨u,v,huv,hPair,hTypes⟩ :=
    rank_twelve_no_eight_nine_seven_terminal_four_a_profile c hH hAlpha hSpokes haH
      hJ hLocal hJ11 hWidth hRet hTotal hFour
  change Q = {u,v} at hPair
  have hqPair : q ∈ ({u,v} : Finset (Fin 67)) := hPair ▸ hqQ
  simp only [mem_insert, mem_singleton] at hqPair
  rcases hqPair with hqu | hqv
  . subst q
    rcases hTypes with h | h | h <;> omega
  . subst q
    rcases hTypes with h | h | h <;> omega

#print axioms rank_twelve_no_eight_a_no_eight_six_and_other_deficient_neighbor
end Erdos151.Order67
