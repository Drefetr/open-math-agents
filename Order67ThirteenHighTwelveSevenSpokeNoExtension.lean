import Order67ThirteenHighTwelveSevenSpokeInactiveTenSeven

/-! Universal no-extension input for the actual common-mark crossing argument. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem no_independent_extension_of_ten_seven_row
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {x : Fin 67}
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx7 : spokes G H x = 7) :
    ∀ y, y ∉ ManyHigh.bareRow G x →
      ¬ G.IsIndepSet (↑(insert y (ManyHigh.bareRow G x) : Finset (Fin 67)) : Set (Fin 67)) := by
  intro y hyB hInd
  let B := ManyHigh.bareRow G x
  have hBcard : B.card = 10 := (TwelveHighUpper.bare_row_card (G := G) x).trans hx10
  have hxB : x ∉ B := by
    intro hxB
    exact G.irrefl (mem_filter.mp hxB).2.1
  have hcut := (bare_row_cut (G := G) (H := H) x).1
  change (B ∩ H).card + spokes G H x = bareDegree G x at hcut
  have hBhigh : (B ∩ H).card = 3 := by omega
  have hLowCard : (B \ H).card = 7 := by
    have hPart := card_sdiff_add_card_inter B H
    omega
  by_cases hyx : y = x
  · subst y
    obtain ⟨z,hz⟩ := card_pos.mp (by rw [hBcard]; decide)
    have hxz : G.Adj x z := (mem_filter.mp hz).2.1
    have hxInsert : x ∈ insert x B := mem_insert_self x B
    have hzInsert : z ∈ insert x B := mem_insert_of_mem hz
    have hxzNe : x ≠ z := by intro heq; subst z; exact G.irrefl hxz
    exact hInd hxInsert hzInsert hxzNe hxz
  · have hI : G.IsIndepSet (insert y B : Finset (Fin 67)) := by simpa [B] using hInd
    have hIcard : (insert y B).card = 11 := by simp [B, hyB, hBcard]
    have hxI : x ∉ insert y B := by
      intro hxI
      rcases mem_insert.mp hxI with hxy | hxB'
      · exact hyx hxy.symm
      · exact hxB hxB'
    have hRet : 7 ≤ bareContacts G (insert y B \ H) x := by
      have hSub : B \ H ⊆ ((insert y B \ H).filter (Bare G x)) := by
        intro z hz
        have hzB := (mem_sdiff.mp hz).1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hzB,(mem_sdiff.mp hz).2⟩,
          (mem_filter.mp hzB).2⟩
      have h := card_le_card hSub
      change (B \ H).card ≤ bareContacts G (insert y B \ H) x at h
      omega
    exact Erdos151.Order67.SevenSpokes.seven_low_extension_impossible
      ctx hH hAlpha hP hxH hx10 hx7 hI hIcard hxI hRet

#print axioms no_independent_extension_of_ten_seven_row
end Erdos151.Order67.SevenSpokes
