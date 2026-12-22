import Order67ThirteenHighTwelveNoEightLowTenWithAImpossible

/-! For six A highs, the two omitted A highs in a four-A terminal are independent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_six_a_four_terminal_omitted_independent
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G v ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v)
    (hFour : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4) :
    G.IsIndepSet ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) \ J) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let T := J ∩ H
  have hSat := rank_twelve_no_eight_nine_seven_terminal_four_a_saturated c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hFour
  have hContact : ∀ x ∈ A \ J, bareContacts G T x = 2 := by
    intro x hx
    have hxA := (mem_sdiff.mp hx).1
    have hxH := (mem_filter.mp hxA).1
    have hxJ := (mem_sdiff.mp hx).2
    by_cases hxv : x = v
    . subst x
      have hRow2 : (bareRow G v ∩ H).card = 2 := by
        have hc := (bare_row_cut (G := G) (H := H) v).1
        omega
      have hEq : T.filter (Bare G v) = bareRow G v ∩ H := by
        ext y
        simp only [T, mem_filter, mem_inter, bareRow, mem_univ, true_and]
        constructor
        . intro hy; exact ⟨hy.2, hy.1.2⟩
        . intro hy
          have hyRow : y ∈ bareRow G v ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy.1⟩, hy.2⟩
          exact ⟨⟨hKeep hyRow, hy.2⟩, hy.1⟩
      change (T.filter (Bare G v)).card = 2
      rw [hEq, hRow2]
    . exact hSat.2.2.2.2 x (mem_sdiff.mpr ⟨hxH, hxJ⟩) hxv
  change G.IsIndepSet (A \ J)
  intro x hx y hy hxy hAdj
  have hx' : x ∈ A \ J := by simpa using hx
  have hy' : y ∈ A \ J := by simpa using hy
  have hxA := (mem_sdiff.mp hx').1
  have hyA := (mem_sdiff.mp hy').1
  have hyH := (mem_filter.mp hyA).1
  have hxType := (mem_filter.mp hxA).2
  have hBare := rank_twelve_nine_seven_pure c hH hAlpha hSpokes (mem_filter.mp hxA).1 hxType.1 hxType.2 y hAdj
  let X := T.filter (Bare G x)
  have hX2 : X.card = 2 := hContact x hx'
  have hyNot : y ∉ X := by intro hyX; exact (mem_sdiff.mp hy').2 (mem_inter.mp (mem_filter.mp hyX).1).1
  have hSub : insert y X ⊆ bareRow G x ∩ H := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | hz
    . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hBare⟩, hyH⟩
    . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, (mem_inter.mp (mem_filter.mp hz).1).2⟩
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hyNot, hX2] at hc
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  omega

#print axioms rank_twelve_no_eight_six_a_four_terminal_omitted_independent
end Erdos151.Order67
