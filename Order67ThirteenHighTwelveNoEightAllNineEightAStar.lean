import Order67ThirteenHighTwelveNoEightAllNineEightAMate

/-! Eight seven-spoke highs and four six-spoke highs force the five-spoke high to see precisely those four. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_eight_a_one_five_star
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw5 : spokes G H w = 5)
    (hA8 : (H.filter (fun v => spokes G H v = 7)).card = 8)
    (hT4 : (H.filter (fun v => spokes G H v = 6)).card = 4)
    (hD : H \ H.filter (fun v => spokes G H v = 7) = H.filter (fun v => spokes G H v = 6) ∪ {w}) :
    let A := H.filter (fun v => spokes G H v = 7)
    let T := H.filter (fun v => spokes G H v = 6)
    H.filter (Bare G w) = T ∧
      (∀ a ∈ H.erase w, bareContacts G (H.erase w) a = 2) ∧
      (∀ S ⊆ H, G.IsIndepSet S → S.card = 6 → (∑ v ∈ S, (7 - spokes G H v)) ≤ 2 →
        (∀ v ∈ H \ S, bareContacts G S v ≤ 2) → w ∉ S) := by
  intro A T
  change H \ A = T ∪ {w} at hD
  change T.card = 4 at hT4
  have hw4 : bareContacts G H w = 4 := by
    have h := all_nine_bare_degree_cut hB hwH
    omega
  have hWNoA : ∀ a ∈ A, ¬ Bare G w a := by
    intro a ha hwa
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, hSH, hI, hS6, _, hKeep, hDef, hCols⟩ :=
      rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
    have hwS := hKeep (mem_filter.mpr ⟨hwH, flipBare hwa⟩)
    have hMatching := eight_a_matching_from_five_spoke_selected hH hB hSp hw5 hD hSH hI hS6 hwS hDef hCols
    change ∀ t ∈ T, bareContacts G T t = 1 at hMatching
    have hTAdj (t : Fin 67) (ht : t ∈ T) : ∃ a ∈ A, Bare G t a := by
      obtain ⟨htH, ht6⟩ := mem_filter.mp ht
      have ht3 := all_nine_bare_degree_cut hB htH
      have h1 := hMatching t ht
      by_contra! h
      have hs : H.filter (Bare G t) ⊆ insert w (T.filter (Bare G t)) := by
        intro u hu
        obtain ⟨huH, htu⟩ := mem_filter.mp hu
        have huD : u ∈ H \ A := mem_sdiff.mpr ⟨huH, fun ha => h u ha htu⟩
        rw [hD] at huD
        exact (mem_union.mp huD).elim (fun h => mem_insert_of_mem (mem_filter.mpr ⟨h, htu⟩))
          (fun h => (mem_singleton.mp h).symm ▸ mem_insert_self _ _)
      have hc := (card_le_card hs).trans (card_insert_le _ _)
      change bareContacts G H t ≤ bareContacts G T t + 1 at hc
      omega
    have hAll (m : Fin 67) (hm : m ∈ T) : Bare G m w := by
      obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (T.filter (Bare G m)).card from by
        change 0 < bareContacts G T m
        rw [hMatching m hm]
        decide)
      obtain ⟨htT, hmt⟩ := mem_filter.mp ht
      obtain ⟨b, hbA, htb⟩ := hTAdj t htT
      obtain ⟨hbH, hb7⟩ := mem_filter.mp hbA
      obtain ⟨J, hJH, hJ, hJ6, _, hJKeep, hJDef, hJCols⟩ :=
        rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB hbH hb7
      have htJ := hJKeep (mem_filter.mpr ⟨(mem_filter.mp htT).1, flipBare htb⟩)
      exact eight_a_omitted_mate_sees_five_spoke_high hH hB hSp hA8 hwH hw5 hD hT4 hMatching htT hm
        (flipBare hmt) hJH hJ hJ6 htJ hJDef hJCols
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card from by omega)
    obtain ⟨m, hm⟩ := card_pos.mp (show 0 < (T.filter (Bare G t)).card from by
      change 0 < bareContacts G T t
      rw [hMatching t ht]
      decide)
    obtain ⟨hmT, htm⟩ := mem_filter.mp hm
    exact htm.2 ⟨w, (hAll t ht).1.symm, (hAll m hmT).1.symm⟩
  have hWSub : H.filter (Bare G w) ⊆ T := by
    intro v hv
    obtain ⟨hvH, hwv⟩ := mem_filter.mp hv
    have hvD : v ∈ H \ A := mem_sdiff.mpr ⟨hvH, fun ha => hWNoA v ha hwv⟩
    rw [hD] at hvD
    exact (mem_union.mp hvD).resolve_right (fun h => hwv.1.ne (mem_singleton.mp h).symm)
  have hW : H.filter (Bare G w) = T := eq_of_subset_of_card_le hWSub (by change T.card ≤ bareContacts G H w; omega)
  have hTInd (t : Fin 67) (ht : t ∈ T) (v : Fin 67) (hv : v ∈ T) : ¬ Bare G t v :=
    fun h => h.2 ⟨w, (mem_filter.mp (hW.symm ▸ ht)).2.1, (mem_filter.mp (hW.symm ▸ hv)).2.1⟩
  refine ⟨hW, ?_, ?_⟩
  · intro a ha
    obtain ⟨haw, haH⟩ := mem_erase.mp ha
    have hCut := all_nine_bare_degree_cut hB haH
    by_cases haA : a ∈ A
    · have hs : H.filter (Bare G a) = (H.erase w).filter (Bare G a) := by
        apply subset_antisymm
        · intro v hv
          obtain ⟨hvH, hav⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hWNoA a haA (flipBare (h ▸ hav)), hvH⟩, hav⟩
        · exact filter_subset_filter _ (erase_subset _ _)
      have h7 := (mem_filter.mp haA).2
      change (H.filter (Bare G a)).card + _ = _ at hCut
      rw [hs] at hCut
      change ((H.erase w).filter (Bare G a)).card = 2
      omega
    · have haD : a ∈ H \ A := mem_sdiff.mpr ⟨haH, haA⟩
      rw [hD] at haD
      have haT := (mem_union.mp haD).resolve_right fun h => haw (mem_singleton.mp h)
      have h6 := (mem_filter.mp haT).2
      have hawB := flipBare (mem_filter.mp (hW.symm ▸ haT)).2
      have hwRow : w ∈ H.filter (Bare G a) := mem_filter.mpr ⟨hwH, hawB⟩
      have hs : (H.erase w).filter (Bare G a) = (H.filter (Bare G a)).erase w := by
        ext v; simp only [mem_filter, mem_erase]; tauto
      change ((H.erase w).filter (Bare G a)).card = 2
      rw [hs, card_erase_of_mem hwRow]
      change (H.filter (Bare G a)).card + _ = _ at hCut
      omega
  · intro S hSH hI hS6 hDef hCols hwS
    have hMatching := eight_a_matching_from_five_spoke_selected hH hB hSp hw5 hD hSH hI hS6 hwS hDef hCols
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card from by omega)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (T.filter (Bare G t)).card from by
      change 0 < bareContacts G T t
      rw [hMatching t ht]
      decide)
    exact hTInd t ht v (mem_filter.mp hv).1 (mem_filter.mp hv).2

#print axioms rank_twelve_no_eight_all_nine_eight_a_one_five_star
end Erdos151.Order67
