import Order67ThirteenHighTwelveNoEightNoTenOneLowerRegular
import Order67ThirteenHighThirteenQEmpty

/-! An eleven terminal saturated on the regular high graph provides five exclusive lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open TwelveHighUpper (exclusiveLows)

open Classical in
theorem rank_twelve_regular_terminal_retained_exclusive
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (huH : u ∈ H) (huJ : u ∉ J)
    (hReg : ∀ x ∈ H.erase u, bareContacts G (H.erase u) x = 2)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hB : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v) :
    (J \ H).filter (Bare G v) ⊆ exclusiveLows G (H.erase u) v := by
  let P := H.erase u
  have hP : P.card = 12 := by simp [P, card_erase_of_mem huH, hH]
  have hSub : J ∩ H ⊆ P := fun x hx =>
    mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hCols := (rank_twelve_regular_high_support_cap hP hReg hSub
    (hJ.mono (coe_subset.mpr inter_subset_left))).2 hWidth
  change (J \ H).filter (Bare G v) ⊆ exclusiveLows G P v
  intro l hl
  obtain ⟨hlL, hvl⟩ := mem_filter.mp hl
  obtain ⟨hlJ, hlH⟩ := mem_sdiff.mp hlL
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => hlH (mem_of_mem_erase h)⟩, hvl, ?_⟩
  intro y hy hyl
  by_contra hyv
  have hyJ : y ∉ J := fun h => hJ h hlJ hyl.1.ne hyl.1
  have h2 := hCols y (mem_sdiff.mpr ⟨hy, fun h => hyJ (mem_inter.mp h).1⟩)
  have hCap := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha
    hvH hJ hLocal hJ11 hWidth hRet hTotal hB hyJ hyv
  let S := (J ∩ H).filter (Bare G y)
  have hNot : l ∉ S := fun h => hlH (mem_inter.mp (mem_filter.mp h).1).2
  have hAdd : insert l S ⊆ J.filter (Bare G y) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_filter.mpr ⟨hlJ, hyl⟩
    · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
  have hCard := card_le_card hAdd
  rw [card_insert_of_notMem hNot, show S.card = 2 from h2] at hCard
  change 3 ≤ bareContacts G J y at hCard
  omega

open Classical in
theorem rank_twelve_one_lower_terminal_exclusive
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (huH : u ∈ H) (huJ : u ∉ J)
    (hReg : ∀ x ∈ H.erase u, bareContacts G (H.erase u) x = 2)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hB : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v) :
    5 ≤ (exclusiveLows G (H.erase u) v).card :=
  hRet.trans (card_le_card (rank_twelve_regular_terminal_retained_exclusive ctx hH hAlpha
    hvH huH huJ hReg hJ hLocal hJ11 hWidth hB hRet hTotal))

#print axioms rank_twelve_one_lower_terminal_exclusive
end Erdos151.Order67
