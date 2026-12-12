import Order67ThirteenHighTwelvePositiveThreeMarksMinimumDegreeMask
import Order67ThirteenHighTwelveThreeMarksSmallDegree

/-! Actual three-mark graph has a minimum-root row of at most three bits. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_three_marks_minimum_small_coded_core {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    let U := H \ M
    M.card = 3 →
    ∃ (r : Fin 67) (k : Fin 1897) (e : Fin 9 ↪ Fin 67)
      (R : Finset (Fin 9)) (code : Fin 512),
      r ∈ U ∧ univ.map e = U.erase r ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      (∀ i, i ∈ R ↔ Bare G r (e i)) ∧
      R.card = bareContacts G U r ∧ R.card ≤ 3 ∧
      (∀ v ∈ U, R.card ≤ bareContacts G U v) ∧
      AtlasIndependentMask (atlasGraphAtNine k) R ∧
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) ∧
      atlasMaskOfNat 9 code.val = R ∧
      (∀ i, R.card ≤ (atlasGraphAtNine k).degree i + (if i ∈ R then 1 else 0)) := by
  intro H M U hm
  have hH : H.card = 13 := hc
  have hPos : 1 ≤ M.card := by omega
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hPos
  obtain ⟨r,k,e,R,hr,he,hCore,hRow,hCard,hMin,hInd,hIso⟩ :=
    three_marks_minimum_unmarked_nine_core hH h hm
  obtain ⟨z,hz,hOff,_,hSmall⟩ :=
    AfterIsolation.rank_twelve_original_three_marks_small_unmarked_degree hG hc hn ha hm
  have hzU : z ∈ U := mem_sdiff.mpr ⟨hz,fun hzM => hOff (mem_filter.mp hzM).2⟩
  have hUH : U ⊆ H := fun _ hv => (mem_sdiff.mp hv).1
  have hContacts : bareContacts G U z ≤ bareContacts G H z := by
    unfold bareContacts
    exact card_le_card (filter_subset_filter _ hUH)
  have hThree : R.card ≤ 3 := (hMin z hzU).trans (hContacts.trans hSmall)
  let code : Fin 512 := ⟨atlasFinsetCode R, by simpa using atlasFinsetCode_lt R⟩
  have hCode : atlasMaskOfNat 9 code.val = R := atlasMaskOfNat_finsetCode R
  have hDegree := minimum_root_row_degree_test hr he hCore hRow hMin
  exact ⟨r,k,e,R,code,hr,he,hCore,hRow,hCard,hThree,hMin,hInd,hIso,hCode,hDegree⟩

#print axioms original_three_marks_minimum_small_coded_core
end Erdos151.Order67.HighCut
