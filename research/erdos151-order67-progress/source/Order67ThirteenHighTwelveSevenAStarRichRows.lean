import Order67ThirteenHighTwelveSevenAStarRichTen
import Order67ThirteenHighTwelveSevenAStarElevenKept

/-! Every marked vertex in a two-mark component contributes four lows unique among the marks. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_seven_a_star_rich_rows
    {G : SimpleGraph (Fin 67)} {H S M : Finset (Fin 67)} {F : Finset (Finset (Fin 67))} {w d : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw4 : spokes G H w = 4) (hM5 : M.card = 5) (hMW : H.filter (Bare G w) = M)
    (hM6 : ∀ v ∈ M, spokes G H v = 6)
    (hReg : ∀ v ∈ H.erase w, bareContacts G (H.erase w) v = 2)
    (hSP : S ⊆ H.erase w) (hSI : G.IsIndepSet S) (hS6 : S.card = 6)
    (hF3 : F.card = 3) (hCover : F.biUnion id = H.erase w) (hSep : (F : Set (Finset (Fin 67))).PairwiseDisjoint id)
    (hShape : ∀ C ∈ F, C.card = 4 ∧ ∀ v ∈ C, ∀ u ∈ H.erase w, Bare G v u → u ∈ C)
    (hdRich : d ∈ (F.filter (fun C => (C ∩ M).card = 2)).biUnion (fun C => C ∩ M)) :
    ∃ R ⊆ lows H, 4 ≤ R.card ∧ ∀ l ∈ R, Bare G d l ∧ ∀ q ∈ M, Bare G q l → q = d := by
  let P := H.erase w
  have hP12 : P.card = 12 := by simp [P, card_erase_of_mem hwH, hH]
  have hMH (q : Fin 67) (hq : q ∈ M) : q ∈ H := (mem_filter.mp (hMW.symm ▸ hq)).1
  have hQW (q : Fin 67) (hq : q ∈ M) : Bare G q w := flipBare (mem_filter.mp (hMW.symm ▸ hq)).2
  have hMP (q : Fin 67) (hq : q ∈ M) : q ∈ P := mem_erase.mpr ⟨(hQW q hq).1.ne, hMH q hq⟩
  obtain ⟨C, hC, hdCM⟩ := mem_biUnion.mp hdRich
  obtain ⟨hCF, hC2⟩ := mem_filter.mp hC
  obtain ⟨hdC, hdM⟩ := mem_inter.mp hdCM
  have hdH := hMH d hdM
  have hd9 := hB d hdH
  have hd6 := hM6 d hdM
  have hRowSum : (∑ x ∈ bareRow G d ∩ H, bareDegree G x) ≤ 28 := by
    have h := (bare_row_cut (G := G) (H := H) d).1
    change (bareRow G d ∩ H).card + spokes G H d = bareDegree G d at h
    have h3 : (bareRow G d ∩ H).card = 3 := by omega
    rw [show (∑ x ∈ bareRow G d ∩ H, bareDegree G x) = ∑ _x ∈ bareRow G d ∩ H, (9 : ℕ) from
      sum_congr rfl (fun x hx => hB x (mem_inter.mp hx).2), sum_const, smul_eq_mul, h3]
    decide
  rcases rank_twelve_no_eight_nine_six_successor_with_both_chains ctx hH hAlpha hSp hdH hd9 hd6 hRowSum with
    ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal, hChain⟩ |
    ⟨J, hJ, hLocal, hJ11, hWidth, hRet, hTotal, _⟩
  · exact rank_twelve_seven_a_star_rich_ten_lows ctx hH hB hwH hM5 hMW hM6 hReg
      hSP hSI hS6 hF3 hCover hSep hShape hdRich hI hLocal hI10 hWidth hRet hTotal hChain
  · let R := (J \ H).filter (Bare G d)
    refine ⟨R, fun l hl => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hl).1).2⟩,
      (by change 4 ≤ bareContacts G (J \ H) d; exact hRet), ?_⟩
    intro l hl
    refine ⟨(mem_filter.mp hl).2, ?_⟩
    by_cases hwJ : w ∈ J
    · obtain ⟨e, he⟩ := card_pos.mp (show 0 < ((C ∩ M).erase d).card from by
        rw [card_erase_of_mem hdCM, hC2]; decide)
      obtain ⟨hed, heCM⟩ := mem_erase.mp he
      obtain ⟨heC, heM⟩ := mem_inter.mp heCM
      have hCP : C ⊆ P := by
        intro v hv
        change v ∈ H.erase w
        exact hCover ▸ mem_biUnion.mpr ⟨C, hCF, hv⟩
      have hedB : ¬ Bare G e d := fun h => h.2 ⟨w, (hQW e heM).1.symm, (hQW d hdM).1.symm⟩
      have hRows := regular_four_component_equal_rows hP12 hReg hSP hSI hS6 hCP (hShape C hCF).2
        (hShape C hCF).1 heC hdC hedB
      have hTwin : H.filter (Bare G e) = H.filter (Bare G d) := by
        ext v
        by_cases hvw : v = w
        · subst v
          simp only [mem_filter, hwH, true_and]
          exact iff_of_true (hQW e heM) (hQW d hdM)
        · have he := congrArg (fun X : Finset (Fin 67) => v ∈ X) hRows
          simpa [P, hvw] using Iff.of_eq he
      exact fun q hq hql => rank_twelve_seven_a_star_eleven_kept ctx hH hAlpha hSp hB hwH hw4 hM5 hMW
        hReg hdM heM hed hTwin hJ hLocal hJ11 hwJ hRet hTotal l hl q hq hql
    · have hSub : J ∩ H ⊆ P := fun v hv =>
        mem_erase.mpr ⟨fun e => hwJ (e ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
      have hCap := (rank_twelve_regular_high_support_cap hP12 hReg hSub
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
      have hdReg : bareContacts G P d = 2 := hReg d (hMP d hdM)
      have hdCap : bareContacts G (J ∩ H) d ≤ bareContacts G P d :=
        card_le_card (filter_subset_filter (Bare G d) hSub)
      have hPart := bareContacts_partition (G := G) (I := J) (H := H) d
      have hRet5 : 5 ≤ bareContacts G (J \ H) d := by omega
      have he := rank_twelve_regular_terminal_retained_exclusive ctx hH hAlpha hdH hwH hwJ hReg hJ
        hLocal hJ11 hJ6 (fun v hv => (hB v (mem_inter.mp hv).2).le) hRet5 hTotal
      exact fun q hq hql => (mem_filter.mp (he hl)).2.2 q (hMP q hq) hql

#print axioms rank_twelve_seven_a_star_rich_rows
end Erdos151.Order67
