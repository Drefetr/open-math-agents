import Order67ThirteenHighTwelveSevenAStarTenComponent

/-! A rich marked vertex's local ten retains four lows unique among the marks. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_seven_a_star_rich_ten_lows
    {G : SimpleGraph (Fin 67)} {H S I M : Finset (Fin 67)} {F : Finset (Finset (Fin 67))} {w d : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hM5 : M.card = 5) (hMW : H.filter (Bare G w) = M)
    (hM6 : ∀ v ∈ M, spokes G H v = 6)
    (hReg : ∀ v ∈ H.erase w, bareContacts G (H.erase w) v = 2)
    (hSP : S ⊆ H.erase w) (hSI : G.IsIndepSet S) (hS6 : S.card = 6)
    (hF3 : F.card = 3) (hCover : F.biUnion id = H.erase w) (hSep : (F : Set (Finset (Fin 67))).PairwiseDisjoint id)
    (hShape : ∀ C ∈ F, C.card = 4 ∧ ∀ v ∈ C, ∀ u ∈ H.erase w, Bare G v u → u ∈ C)
    (hdRich : d ∈ (F.filter (fun C => (C ∩ M).card = 2)).biUnion (fun C => C ∩ M))
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) (hChain : EnlargementChain (bareRow G d) I 1) :
    ∃ R ⊆ lows H, 4 ≤ R.card ∧ ∀ l ∈ R, Bare G d l ∧ ∀ q ∈ M, Bare G q l → q = d := by
  let P := H.erase w
  let D := (F.filter (fun C => (C ∩ M).card = 2)).biUnion (fun C => C ∩ M)
  let L₀ := (I \ H).filter (Bare G d)
  have hP12 : P.card = 12 := by simp [P, card_erase_of_mem hwH, hH]
  have hCP (C : Finset (Fin 67)) (hC : C ∈ F) : C ⊆ P := by
    intro v hv
    change v ∈ H.erase w
    exact hCover ▸ mem_biUnion.mpr ⟨C, hC, hv⟩
  have hWB (q : Fin 67) (hq : q ∈ M) : Bare G q w := flipBare (mem_filter.mp (hMW.symm ▸ hq)).2
  have hQH (q : Fin 67) (hq : q ∈ M) : q ∈ H := (mem_filter.mp (hMW.symm ▸ hq)).1
  have hMP : M ⊆ P := fun q hq => mem_erase.mpr ⟨(hWB q hq).1.ne, hQH q hq⟩
  have hMI (q : Fin 67) (hq : q ∈ M) (v : Fin 67) (hv : v ∈ M) : ¬ Bare G q v :=
    fun h => h.2 ⟨w, (hWB q hq).1.symm, (hWB v hv).1.symm⟩
  have hCmax (C : Finset (Fin 67)) (hC : C ∈ F) : (C ∩ M).card ≤ 2 := by
    have hc := regular_closed_bare_independent_cap hReg (hCP C hC) (hShape C hC).2 hMI
    have h4 := (hShape C hC).1
    omega
  obtain ⟨hCmin, hDM, hD4⟩ := three_components_five_marks_rich hF3 hCover hSep hMP hM5 hCmax
  change D ⊆ M at hDM
  change 4 ≤ D.card at hD4
  have hdD : d ∈ D := hdRich
  obtain ⟨C, hC, hdCM⟩ := mem_biUnion.mp hdRich
  obtain ⟨hCF, hC2⟩ := mem_filter.mp hC
  obtain ⟨hdC, hdM⟩ := mem_inter.mp hdCM
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < ((C ∩ M).erase d).card from by
    rw [card_erase_of_mem hdCM, hC2]; decide)
  obtain ⟨hed, heCM⟩ := mem_erase.mp he
  obtain ⟨heC, heM⟩ := mem_inter.mp heCM
  have heD : e ∈ D := mem_biUnion.mpr ⟨C, hC, heCM⟩
  have hRows := regular_four_component_equal_rows hP12 hReg hSP hSI hS6 (hCP C hCF) (hShape C hCF).2
    (hShape C hCF).1 heC hdC (hMI e heM d hdM)
  have hTwin : H.filter (Bare G e) = H.filter (Bare G d) := by
    ext v
    by_cases hvw : v = w
    · subst v
      simp only [mem_filter, hwH, true_and]
      exact iff_of_true (hWB e heM) (hWB d hdM)
    · have he := congrArg (fun X : Finset (Fin 67) => v ∈ X) hRows
      simpa [P, hvw] using Iff.of_eq he
  obtain ⟨hI5, hKeep, heI, he3, hCaps⟩ := rank_twelve_all_nine_twin_ten_budget ctx hB (hQH d hdM)
    (hM6 d hdM) hed hTwin hI hLocal hI10 hWidth hRet hTotal hChain
  have hwI : w ∈ I := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hWB d hdM⟩, hwH⟩)
  have hOmit (q : Fin 67) (hq : q ∈ M) : q ∉ I := fun h => hI h hwI (hWB q hq).1.ne (hWB q hq).1
  let X := (I ∩ H).erase w
  have hX4 : X.card = 4 := by change ((I ∩ H).erase w).card = 4; rw [card_erase_of_mem (mem_inter.mpr ⟨hwI,hwH⟩), hI5]
  have hXI : X ⊆ I := (erase_subset _ _).trans inter_subset_left
  have hXP : X ⊆ P := fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_inter.mp (mem_of_mem_erase hv)).2⟩
  have hOther := seven_a_star_ten_other_components hP12 hReg hSP hSI hS6 hF3 hCover hSep hShape hCmin
    (show w ∉ P from notMem_erase _ _) hwI hWB hI hXI hXP hX4 hCF hdC heC hCaps
  have hCM : C ∩ M = {d,e} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hdCM (singleton_subset_iff.mpr heCM))
    rw [card_pair hed.symm, hC2]
  have hEHigh : 3 ≤ bareContacts G (I ∩ H) e := by
    let Y := bareRow G d ∩ H
    have hy3 : Y.card = 3 := by
      have hh := (bare_row_cut (G := G) (H := H) d).1
      change Y.card + spokes G H d = _ at hh
      rw [hM6 d hdM, hB d (hQH d hdM)] at hh
      omega
    have hs : Y ⊆ (I ∩ H).filter (Bare G e) := by
      intro v hv
      obtain ⟨hvR, hvH⟩ := mem_inter.mp hv
      have h : v ∈ H.filter (Bare G d) := mem_filter.mpr ⟨hvH, (mem_filter.mp hvR).2⟩
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hv,hvH⟩, (mem_filter.mp (hTwin.symm ▸ h)).2⟩
    exact hy3.symm ▸ card_le_card hs
  have hNoLow (q : Fin 67) (hq : q ∈ D) (hqd : q ≠ d) : bareContacts G (I \ H) q = 0 := by
    by_cases hqe : q = e
    · subst q
      have h := bareContacts_partition (G := G) (I := I) (H := H) e
      omega
    · obtain ⟨B, hB, hqBM⟩ := mem_biUnion.mp hq
      obtain ⟨hBF, hB2⟩ := mem_filter.mp hB
      obtain ⟨hqB, hqM⟩ := mem_inter.mp hqBM
      have hBC : B ≠ C := by
        intro h
        have he : q ∈ ({d,e} : Finset _) := hCM ▸ h ▸ hqBM
        simp [hqd, hqe] at he
      have hBOne := hOther B hBF hBC
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (B ∩ X).card from hBOne.symm ▸ (by decide : 0 < 1))
      obtain ⟨haB, haX⟩ := mem_inter.mp ha
      have haI := hXI haX
      have hRow := regular_four_component_full_independent_side hP12 hReg hSP hSI hS6
        (hCP B hBF) (hShape B hBF).2 (hShape B hBF).1 (inter_subset_left : B ∩ M ⊆ B) hB2.ge
        (fun u hu v hv => hMI u (mem_inter.mp hu).2 v (mem_inter.mp hv).2) haB (fun h => hOmit a (mem_inter.mp h).2 haI)
      have haq := flipBare (hRow q hqBM)
      have h2 : 2 ≤ bareContacts G (I ∩ H) q := by
        have hs : ({w,a} : Finset _) ⊆ (I ∩ H).filter (Bare G q) := insert_subset
          (mem_filter.mpr ⟨mem_inter.mpr ⟨hwI, hwH⟩, hWB q hqM⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_of_mem_erase haX, haq⟩))
        have hc := card_le_card hs
        rw [card_pair (mem_erase.mp haX).1.symm] at hc
        exact hc
      have h := bareContacts_partition (G := G) (I := I) (H := H) q
      have hCap := hCaps q (hOmit q hqM) hqd hqe
      omega
  let U := M \ D
  have hU1 : U.card ≤ 1 := by change (M \ D).card ≤ 1; rw [card_sdiff_of_subset hDM, hM5]; omega
  have hCap (q : Fin 67) (hq : q ∈ U) : bareContacts G (I \ H) q ≤ 1 := by
    obtain ⟨hqM, hqD⟩ := mem_sdiff.mp hq
    have hq := hCaps q (hOmit q hqM) (fun h => hqD (h.symm ▸ hdD)) (fun h => hqD (h.symm ▸ heD))
    have h := bareContacts_partition (G := G) (I := I) (H := H) q
    have hwPos : 0 < bareContacts G (I ∩ H) q := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_inter.mpr ⟨hwI, hwH⟩, hWB q hqM⟩⟩
    omega
  let R := L₀.filter (fun l => bareContacts G U l = 0)
  let Bad := L₀.filter (fun l => bareContacts G U l ≠ 0)
  have hBad : Bad.card ≤ 1 := by
    have hlo := sum_le_sum (s := Bad) (f := fun _ => (1 : ℕ)) (g := bareContacts G U) (fun l hl => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hl).2)
    rw [sum_const, smul_eq_mul, mul_one, sum_bareContacts_comm Bad U] at hlo
    have hUp := sum_le_sum (s := U) (f := bareContacts G Bad) (g := fun _ => (1 : ℕ)) (fun q hq =>
      (card_le_card (filter_subset_filter (Bare G q) ((filter_subset _ _).trans (filter_subset _ _) : Bad ⊆ I \ H))).trans (hCap q hq))
    rw [sum_const, smul_eq_mul, mul_one] at hUp
    omega
  have hR4 : 4 ≤ R.card := by
    have h := card_filter_add_card_filter_not (s := L₀) (fun l => bareContacts G U l = 0)
    change R.card + Bad.card = L₀.card at h
    change 5 ≤ L₀.card at hRet
    omega
  refine ⟨R, fun l hl => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hl).1).1).2⟩,
    hR4, ?_⟩
  intro l hl
  obtain ⟨hlL₀, hl0⟩ := mem_filter.mp hl
  obtain ⟨hlI, hdl⟩ := mem_filter.mp hlL₀
  refine ⟨hdl, ?_⟩
  intro q hqM hql
  by_contra hqd
  by_cases hqD : q ∈ D
  · have hzero := hNoLow q hqD hqd
    have hPos : 0 < bareContacts G (I \ H) q := card_pos.mpr ⟨l, mem_filter.mpr ⟨hlI, hql⟩⟩
    omega
  · have hPos : 0 < bareContacts G U l := card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqM, hqD⟩, flipBare hql⟩⟩
    omega

#print axioms rank_twelve_seven_a_star_rich_ten_lows
end Erdos151.Order67
