import Order67ThirteenHighTwelveNoPSixNoMixedIsolationStarTerminal
import Order67PEmptySixIsolatedStarFinish


/-! A degree-ten star excludes all near-hub enlargements. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem rank_twelve_no_p_six_isolated_star_near_false
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv4 : spokes G H v = 4)
    (hI : G.IsIndepSet I) (hn : 9 ≤ I.card)
    (ht : (I ∩ H).card + 16 ≤ 2 * I.card)
    (hr : 16 ≤ I.card + bareContacts G (I \ H) u) : False := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨hEdge,hGrades⟩ := noP_six_isolated_four_spoke_star hH hCount ctx.spokesCap hIso hv hv10 hv4
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let A := (I \ H).filter (Bare G u)
  have hAsub : A ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hALost := (card_le_card (sdiff_subset_sdiff_left J hAsub)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxA
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (A ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hAcard : A.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hEx
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  let S := J ∩ H
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  change S.card + _ ≤ (I ∩ H).card + 2 * m at hWidth
  have hSumL := sum_le_sum (s := J \ H) fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hSumL
  have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ J, bareDegree G x at hRaw
  have hBound : ((∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * S.card) ∨
      ((∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * S.card + 2 ∧ S.card ≤ 7) := by
    by_cases hvJ : v ∈ J
    · right
      have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
      have hSpos : 0 < S.card := card_pos.mpr ⟨v,hvS⟩
      have hWidthS : S.card ≤ 7 := by
        have hSub : S ⊆ insert v U := by
          intro x hx
          obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
          by_cases hxv : x = v
          · exact mem_insert.mpr (Or.inl hxv)
          · apply mem_insert_of_mem
            by_contra hxU
            have hxE := hEdge x (mem_erase.mpr ⟨hxv,mem_sdiff.mpr ⟨hxH,hxU⟩⟩)
            exact hJ hvJ hxJ (fun he => hxv he.symm) hxE.1
        have hLe := (card_le_card hSub).trans (card_insert_le _ _)
        have hU6 : U.card = 6 := hCount
        omega
      have hSum := sum_le_sum (s := S.erase v) fun x hx =>
        hGrades x (mem_inter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1
      rw [sum_const,smul_eq_mul,card_erase_of_mem hvS] at hSum
      have hE := sum_erase_add S (bareDegree G) hvS
      change (∑ x ∈ S.erase v, bareDegree G x) ≤ (S.card - 1) * 8 at hSum
      change (∑ x ∈ S.erase v, bareDegree G x) + bareDegree G v = ∑ x ∈ S, bareDegree G x at hE
      rw [hv10] at hE
      omega
    · left
      have hSum := sum_le_sum (s := S) fun x hx =>
        hGrades x (mem_inter.mp hx).2 (fun he => hvJ (he ▸ (mem_inter.mp hx).1))
      rw [sum_const,smul_eq_mul] at hSum
      omega
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 := by omega
  rcases hRank with h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal h
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h
    omega

#print axioms rank_twelve_no_p_six_isolated_star_near_false
open Classical in
theorem rank_twelve_no_p_six_isolated_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    {v : Fin 67} (hv : v ∈ H) (hv10 : bareDegree G v = 10) : False := by
  obtain ⟨J,_,_,_,_,_,hv4,_,_,_,_⟩ :=
    rank_twelve_no_p_six_isolated_grade_ten_terminal ctx hH hAlpha hP hCount hIso hv hv10
  apply noP_six_isolated_of_near_exclusion ctx.fourFree ctx.no14 hCount
  intro u _ _ I hI hn ht hr
  exact rank_twelve_no_p_six_isolated_star_near_false (u := u) ctx hH hAlpha
    hCount hIso hv hv10 hv4 hI hn ht hr

#print axioms rank_twelve_no_p_six_isolated_no_grade_ten

end Erdos151.Order67.ThirteenHighThirteen
