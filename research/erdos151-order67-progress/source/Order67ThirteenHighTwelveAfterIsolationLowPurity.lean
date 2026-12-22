import Order67ThirteenHighTwelveAfterIsolationLowPurityEndpoint
import Order67ThirteenHighTwelveBareRowSuccessor

/-! Low purity of the two boundary types from a genuine ordinary enlargement. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent)

open Classical in
theorem gen03_boundary_high_low_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hpH : p ∈ H)
    (hpType : (bareDegree G p = 9 ∧ spokes G H p = 7) ∨
      (bareDegree G p = 10 ∧ spokes G H p = 6)) :
    ∀ x ∈ lows H, G.Adj p x → Bare G p x := by
  intro x hxLow hpx
  by_contra hxBare
  have hxH : x ∉ H := (mem_sdiff.mp hxLow).2
  let B := bareRow G p
  let L := B \ H
  let I := insert x B
  have hBind : G.IsIndepSet B := bare_row_independent p
  have hBcard : B.card = bareDegree G p := bare_row_card p
  have hBwidth : (B ∩ H).card + spokes G H p = bareDegree G p := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    exact hh
  have hLcard : L.card = spokes G H p := by
    have hh := card_sdiff_add_card_inter B H
    change L.card + (B ∩ H).card = B.card at hh
    omega
  have hxB : x ∉ B := fun h => hxBare (mem_filter.mp h).2
  have hMiss : ∀ t ∈ B, ¬ G.Adj x t := by
    intro t ht hxt
    exact (mem_filter.mp ht).2.2 ⟨x,hpx.symm,hxt⟩
  have hI : G.IsIndepSet I := indep_insert_of_misses hBind hMiss
  have hIcard : I.card = bareDegree G p + 1 := by
    change (insert x B).card = _
    rw [card_insert_of_notMem hxB,hBcard]
  have hIwidth : (I ∩ H).card = (B ∩ H).card := by
    have he : I ∩ H = B ∩ H := by ext y; simp [I,hxH,and_or_left]
    rw [he]
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hJcard : J.card = bareDegree G p + 1 + m := by
    have hh := (enlargement_chain_bounds hChain).1
    omega
  have hJ12 : J.card ≤ 12 := by have hh := hJ.card_le_indepNum; omega
  have hSteps : m ≤ 2 := by rcases hpType with h | h <;> omega
  have hJ10 : 10 ≤ J.card := by rcases hpType with h | h <;> omega
  have hGrowth := enlargement_chain_high_count (H := H) hChain
  have hWidth : (J ∩ H).card + 18 ≤ 2 * J.card := by rcases hpType with h | h <;> omega
  have hRet := enlargement_chain_retains_lows hChain (show (∅ : Finset (Fin 67)) ⊆ I from empty_subset _)
    (show L ⊆ I from sdiff_subset.trans (subset_insert x B)) (disjoint_empty_left L)
  simp only [empty_sdiff,card_empty,Nat.sub_zero] at hRet
  have hRetSub : L ∩ J ⊆ (J \ H).filter (Bare G p) := by
    intro t ht
    obtain ⟨htL,htJ⟩ := mem_inter.mp ht
    obtain ⟨htB,htH⟩ := mem_sdiff.mp htL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨htJ,htH⟩,(mem_filter.mp htB).2⟩
  have hRetCount := card_le_card hRetSub
  change (L ∩ J).card ≤ bareContacts G (J \ H) p at hRetCount
  have hRetLow : 17 ≤ bareContacts G (J \ H) p + J.card := by rcases hpType with h | h <;> omega
  have hAll := enlargement_chain_retains_lows hChain (show (∅ : Finset (Fin 67)) ⊆ I from empty_subset _)
    (show B ⊆ I from subset_insert x B) (disjoint_empty_left B)
  simp only [empty_sdiff,card_empty,Nat.sub_zero] at hAll
  have hAllSub : B ∩ J ⊆ J.filter (Bare G p) := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_inter.mp ht).2,(mem_filter.mp (mem_inter.mp ht).1).2⟩
  have hAllCount := card_le_card hAllSub
  change (B ∩ J).card ≤ bareContacts G J p at hAllCount
  have hTot : 19 ≤ bareContacts G J p + J.card := by rcases hpType with h | h <;> omega
  have hpJ : p ∉ J := by
    intro hpJ
    have hpPos : 0 < bareContacts G J p := by omega
    obtain ⟨t,ht⟩ := card_pos.mp hpPos
    have hpt := (mem_filter.mp ht).2
    exact hJ hpJ (mem_filter.mp ht).1 hpt.1.ne hpt.1
  have hp8 : spokes G H p ≠ 8 := by rcases hpType with h | h <;> omega
  exact gen03_no_low_witness_endpoint ctx hH hAlpha hP hm hGrade hpH hp8 hJ hLocal hpJ hJ10 hJ12 hWidth hRetLow hTot

#print axioms gen03_boundary_high_low_pure
end Erdos151.Order67
