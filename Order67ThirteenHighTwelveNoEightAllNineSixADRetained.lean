import Order67ThirteenHighTwelveNoEightAllNineSixATenRows
import Order67ThirteenHighTwelveNoEightNoTenOneLowerTerminalExclusive
import Order67ThirteenHighTwelveElevenThreeRetainFourDeficit

/-! Each of the six three-neighbour highs contributes five lows unique among those six highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_all_nine_six_a_d_retained
    {G : SimpleGraph (Fin 67)} {H A D : Finset (Fin 67)} {w d : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw3 : spokes G H w = 3) (hPart : H.erase w = A ∪ D)
    (hD6 : D.card = 6) (hdD : d ∈ D)
    (hD : ∀ d ∈ D, spokes G H d = 6 ∧ Bare G d w ∧ bareContacts G A d = 2 ∧
      ∃ e ∈ D, e ≠ d ∧ H.filter (Bare G e) = H.filter (Bare G d))
    (hA2 : ∀ a ∈ A, bareContacts G D a = 2)
    (hReg : ∀ v ∈ H.erase w, bareContacts G (H.erase w) v = 2) :
    ∃ R : Finset (Fin 67), R ⊆ (lows H).filter (Bare G d) ∧ 5 ≤ R.card ∧
      ∀ l ∈ R, ∀ q ∈ D, Bare G q l → q = d := by
  have hDP : D ⊆ H.erase w := fun v hv => hPart.symm ▸ mem_union_right _ hv
  have hDH := hDP.trans (erase_subset _ _)
  have hdH := hDH hdD
  have hd9 := hB d hdH
  obtain ⟨hd6, hdw, _, e, heD, hed, hTwin⟩ := hD d hdD
  let B := bareRow G d
  let X := B ∩ H
  have hX3 : X.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) d).1
    change X.card + spokes G H d = bareDegree G d at h
    omega
  have hwX : w ∈ X := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdw⟩, hwH⟩
  have hRowSum : (∑ x ∈ B ∩ H, bareDegree G x) ≤ 28 := by
    change ∑ x ∈ X, bareDegree G x ≤ 28
    rw [show (∑ x ∈ X, bareDegree G x) = ∑ _x ∈ X, (9 : ℕ) from
      sum_congr rfl (fun x hx => hB x (mem_inter.mp hx).2), sum_const, smul_eq_mul, hX3]
    decide
  have hLows (I : Finset (Fin 67)) : (I \ H).filter (Bare G d) ⊆ (lows H).filter (Bare G d) := by
    intro l hl
    obtain ⟨h, hdl⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩, hdl⟩
  rcases rank_twelve_no_eight_nine_six_successor_with_both_chains ctx hH hAlpha hSp hdH hd9 hd6 hRowSum with
    ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal, hChain⟩ |
    ⟨J, hJ, hLocal, hJ11, hWidth, hRet, hTotal, hChain⟩
  · exact ⟨(I \ H).filter (Bare G d), hLows I, hRet,
      rank_twelve_no_eight_all_nine_six_a_d_ten_rows ctx hB hdD heD hed hD6 hDH hd6 hTwin
        hwH (fun q hq => (hD q hq).2.1)
        hPart hA2 hI hLocal hI10 hWidth hRet hTotal hChain⟩
  · have hwJ : w ∉ J := by
      intro hwJ
      have hDef := rank_twelve_eleven_retaining_four_deficit_le_three ctx hH hAlpha hSp hdH hJ hJ11 hRet
      have hwDef := single_le_sum (s := J ∩ H) (f := fun v => 7 - spokes G H v)
        (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hwJ, hwH⟩)
      omega
    have hSub : J ∩ H ⊆ H.erase w := fun v hv =>
      mem_erase.mpr ⟨fun e => hwJ (e ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
    have hP : (H.erase w).card = 12 := by rw [card_erase_of_mem hwH, hH]
    have hCap := (rank_twelve_regular_high_support_cap hP hReg hSub
      (hJ.mono (coe_subset.mpr inter_subset_left))).1
    have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
    have hdJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) d)
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hdJ⟩)
    have hBudget := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 9)
      (fun v hv => (hB v (mem_inter.mp hv).2).le)
    have hCard := (card_sdiff_add_card_inter J H).trans hJ11
    have hJ6 : (J ∩ H).card = 6 := by omega
    have hLow6 : (B \ H).card = 6 := by
      have h := card_sdiff_add_card_inter B H
      have hB9 : B.card = 9 := hd9
      change (B \ H).card + X.card = B.card at h
      omega
    have hLost : 0 < (X \ J).card := card_pos.mpr ⟨w, mem_sdiff.mpr ⟨hwX, hwJ⟩⟩
    have hKeeps := enlargement_chain_retains_lows hChain (show X ⊆ B from inter_subset_left)
      (sdiff_subset : B \ H ⊆ B) (show Disjoint X (B \ H) from disjoint_left.mpr fun x hx hl =>
        (mem_sdiff.mp hl).2 (mem_inter.mp hx).2)
    have hc := card_le_card (show (B \ H) ∩ J ⊆ (J \ H).filter (Bare G d) from by
      intro l hl
      obtain ⟨hlB, hlJ⟩ := mem_inter.mp hl
      obtain ⟨hlB, hlH⟩ := mem_sdiff.mp hlB
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlJ, hlH⟩, (mem_filter.mp hlB).2⟩)
    change ((B \ H) ∩ J).card ≤ bareContacts G (J \ H) d at hc
    have hRet5 : 5 ≤ bareContacts G (J \ H) d := by omega
    have he := rank_twelve_regular_terminal_retained_exclusive ctx hH hAlpha hdH hwH hwJ hReg hJ
      hLocal hJ11 hJ6 (fun v hv => (hB v (mem_inter.mp hv).2).le) hRet5 hTotal
    exact ⟨(J \ H).filter (Bare G d), hLows J, hRet5,
      fun l hl q hq hql => (mem_filter.mp (he hl)).2.2 q (hDP hq) hql⟩

#print axioms rank_twelve_no_eight_all_nine_six_a_d_retained
end Erdos151.Order67
