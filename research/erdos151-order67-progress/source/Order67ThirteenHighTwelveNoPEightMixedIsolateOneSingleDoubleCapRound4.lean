import Order67ThirteenHighTwelveNoPEightMixedIsolateOneSingleCrossingRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOneSingleAccountingRound4
/-! A single center has capacity for at most one double-center edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_one_isolate_single_double_cap_round4
    {G : SimpleGraph (Fin 67)} {H S D : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) (hM0 : (noPEightPairMembers G H).card = 0)
    (hpS : p ∈ S) (hS3 : S.card = 3)
    (hSX : S ⊆ H \ (H.filter fun x => spokes G H x = 8))
    (hDX : D ⊆ H \ (H.filter fun x => spokes G H x = 8))
    (hDis : Disjoint S D)
    (hS1 : ∀ q ∈ S, (noPMixedLeaves G H q).card = 1) :
    bareContacts G D p ≤ 1 := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := noPMixedLeaves G H
  let T := S.erase p
  have hpX := hSX hpS
  have hpH := (mem_sdiff.mp hpX).1
  have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH,he⟩)
  have hp1 : (F p).card = 1 := hS1 p hpS
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (F p).card)
  have huU := (mem_filter.mp hu).1
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  have hpu := (mem_filter.mp hu).2
  obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 (flipBare hpu).1
  have hBudget := K.one_isolate_single_exterior_crossing_budget_round4 ctx hH hAlpha hP h8
    huH hu8 hpH hp8 (flipBare hpu) hI1 hM0 hp1
  have hT2 : T.card = 2 := by rw [card_erase_of_mem hpS,hS3]
  have hSub : T ⊆ X.erase p := by
    intro q hq
    exact mem_erase.mpr ⟨(mem_erase.mp hq).1,hSX (mem_erase.mp hq).2⟩
  have hT1 : ∀ q ∈ T, (F q).card = 1 := fun q hq => hS1 q (mem_of_mem_erase hq)
  have hAccount := no_p_eight_single_deficit_accounting_round4 (G := G) (F := F) (p := p)
    (c := 7 - spokes G H p) (b := 1) hSub hT1 hBudget
  have hpSp := ctx.spokesCap p hpH
  have hp7 : spokes G H p ≤ 7 := by omega
  have hEnough : 8 ≤ spokes G H p + bareContacts G T p := by omega
  let B := (D.filter (Bare G p)) ∪ (T.filter (Bare G p))
  have hDT : Disjoint (D.filter (Bare G p)) (T.filter (Bare G p)) := by
    apply Finset.disjoint_left.mpr
    intro q hqD hqT
    have hqS := mem_of_mem_erase (mem_filter.mp hqT).1
    exact Finset.disjoint_left.mp hDis hqS (mem_filter.mp hqD).1
  have hBU : ∀ q ∈ B, q ∉ U := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · exact (mem_sdiff.mp (hDX (mem_filter.mp hq).1)).2
    · exact (mem_sdiff.mp (hSX (mem_of_mem_erase (mem_filter.mp hq).1))).2
  have huNotB : u ∉ B := fun huB => hBU u huB huU
  have hSubH : insert u B ⊆ H.filter (Bare G p) := by
    intro q hq
    rcases mem_insert.mp hq with he | hq
    · subst q; exact mem_filter.mpr ⟨huH,hpu⟩
    · rcases mem_union.mp hq with hq | hq
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (hDX (mem_filter.mp hq).1)).1,(mem_filter.mp hq).2⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (hSX (mem_of_mem_erase (mem_filter.mp hq).1))).1,(mem_filter.mp hq).2⟩
  have hh := card_le_card hSubH
  rw [card_insert_of_notMem huNotB,show B.card = (D.filter (Bare G p)).card + (T.filter (Bare G p)).card from card_union_of_disjoint hDT] at hh
  change bareContacts G D p + bareContacts G T p + 1 ≤ bareContacts G H p at hh
  obtain ⟨hAdd,hCut⟩ := bare_row_cut (G := G) (H := H) p
  have hGrade := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
  omega
#print axioms no_p_eight_one_isolate_single_double_cap_round4
end Erdos151.Order67
