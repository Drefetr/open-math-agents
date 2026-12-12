import Order67ThirteenHighTwelvePositiveThreeMarksSmallRowCatalogue

/-! Original graph coverage by the checked nine-core/small-row catalogue. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_three_marks_in_nine_small_row_catalogue {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    let U := H \ M
    M.card = 3 →
    ∃ (r : Fin 67) (k : Fin 1897) (e : Fin 9 ↪ Fin 67)
      (R : Finset (Fin 9)) (code : Fin 512),
      code ∈ nineSmallRowCodes ∧ r ∈ U ∧ univ.map e = U.erase r ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      (∀ i, i ∈ R ↔ Bare G r (e i)) ∧
      R.card = bareContacts G U r ∧
      (∀ v ∈ U, R.card ≤ bareContacts G U v) ∧
      AtlasIndependentMask (atlasGraphAtNine k) R ∧
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) ∧
      atlasMaskOfNat 9 code.val = R ∧
      (∀ i, R.card ≤ (atlasGraphAtNine k).degree i + (if i ∈ R then 1 else 0)) := by
  intro H M U hm
  obtain ⟨r,k,e,R,code,hr,he,hCore,hRow,hCard,hThree,hMin,hInd,hIso,hCode,hDegree⟩ :=
    original_three_marks_minimum_small_coded_core hG hc hn ha hm
  have hMem : code ∈ nineSmallRowCodes := by
    simp only [nineSmallRowCodes,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    rw [hCode]
    exact hThree
  exact ⟨r,k,e,R,code,hMem,hr,he,hCore,hRow,hCard,hMin,hInd,hIso,hCode,hDegree⟩

#print axioms original_three_marks_in_nine_small_row_catalogue
end Erdos151.Order67.HighCut
