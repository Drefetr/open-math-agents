import Order67ThirteenHighTwelveNoPTenMixedPurityBudgetRound4
import Order67ThirteenHighTwelveBareRowSuccessor
/-! Actual enlargement chains force (9,7) purity when all high grades are at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open Classical in
theorem rank_twelve_no_p_ten_mixed_nine_seven_pure_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 12)
    (hGrade : ∀ t ∈ H, bareDegree G t ≤ 9)
    (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) : PureAt G p := by
  intro x hpx
  by_contra hxBare
  let B := bareRow G p
  have hBind : G.IsIndepSet B := bare_row_independent p
  have hB9 : B.card = 9 := (bare_row_card p).trans hp9
  have hBWidth : (B ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    change (B ∩ H).card + spokes G H p = bareDegree G p at hh
    omega
  have hxB : x ∉ B := fun h => hxBare (mem_filter.mp h).2
  have hMiss : ∀ t ∈ B, ¬ G.Adj x t := by
    intro t ht hxt
    exact (mem_filter.mp ht).2.2 ⟨ x,hpx.symm,hxt⟩
  let I := insert x B
  have hI : G.IsIndepSet I := indep_insert_of_misses hBind hMiss
  have hI10 : I.card = 10 := by change (insert x B).card = 10; rw [card_insert_of_notMem hxB,hB9]
  have hIWidth : (I ∩ H).card ≤ 3 := by
    have hs : I ∩ H ⊆ insert x (B ∩ H) := by
      intro t ht
      rcases mem_insert.mp (mem_inter.mp ht).1 with he | he
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨ he,(mem_inter.mp ht).2⟩)
    have hh := card_le_card hs
    have hc := card_insert_le x (B ∩ H)
    omega
  obtain ⟨ J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hSize := (enlargement_chain_bounds hChain).1
  have hJSize : J.card = 10 + m := by change J.card = I.card + m at hSize; omega
  have hm : m ≤ 2 := by have hh := hJ.card_le_indepNum; omega
  have hGrowth := enlargement_chain_high_count (H := H) hChain
  have hJWidth : (J ∩ H).card ≤ 3 + 2 * m := by omega
  have hRet := enlargement_chain_retains_lows hChain (show (∅ : Finset (Fin 67)) ⊆ I from empty_subset _)
    (show B ⊆ I from subset_insert x B) (disjoint_empty_left B)
  simp only [empty_sdiff,card_empty,Nat.sub_zero] at hRet
  have hRet' : 9 ≤ (B ∩ J).card + m := by omega
  have hSub : B ∩ J ⊆ J.filter (Bare G p) := by
    intro t ht
    exact mem_filter.mpr ⟨ (mem_inter.mp ht).2,(mem_filter.mp (mem_inter.mp ht).1).2⟩
  have hKeepCard := card_le_card hSub
  change (B ∩ J).card ≤ bareContacts G J p at hKeepCard
  have hKeep : 9 ≤ bareContacts G J p + m := by omega
  have hpJ : p ∉ J := by
    intro hpJ
    have hpPos : 0 < bareContacts G J p := by omega
    obtain ⟨ t,ht⟩ := card_pos.mp hpPos
    have hpt := (mem_filter.mp ht).2
    exact hJ hpJ (mem_filter.mp ht).1 hpt.1.ne hpt.1
  exact rank_twelve_no_p_ten_mixed_local_nine_contacts_impossible_round4 ctx hGrade hJ hLocal hJSize hm hJWidth hpJ hKeep
#print axioms rank_twelve_no_p_ten_mixed_nine_seven_pure_round4
end Erdos151.Order67
