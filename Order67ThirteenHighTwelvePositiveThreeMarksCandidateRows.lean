import Order67ThirteenHighTwelvePositiveThreeMarksSmallRowCaller

/-! Filter the 130 rows by checked physical triangle and minimum-degree tests. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

def nineCoreDegree (k : Fin 1897) (i : Fin 9) : Nat := by
  letI : DecidableRel (atlasGraphAtNine k).Adj := by
    change DecidableRel (atlasGraphOfRows (n := 9) (atlasLevel9Rows[k.val]?.getD #[])).Adj
    infer_instance
  exact (univ.filter ((atlasGraphAtNine k).Adj i)).card

open Classical in
theorem nine_core_degree_eq (k : Fin 1897) (i : Fin 9) :
    nineCoreDegree k i = (atlasGraphAtNine k).degree i := by
  unfold nineCoreDegree
  rw [← (atlasGraphAtNine k).card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp

def nineCoreCandidateRows (k : Fin 1897) : List (Fin 512) := by
  letI : DecidableRel (atlasGraphAtNine k).Adj := by
    change DecidableRel (atlasGraphOfRows (n := 9) (atlasLevel9Rows[k.val]?.getD #[])).Adj
    infer_instance
  letI (R : Finset (Fin 9)) : Decidable (AtlasIndependentMask (atlasGraphAtNine k) R) := by
    unfold AtlasIndependentMask
    infer_instance
  exact nineSmallRowCodes.filter fun code => decide (
    AtlasIndependentMask (atlasGraphAtNine k) (atlasMaskOfNat 9 code.val) ∧
    ∀ i, (atlasMaskOfNat 9 code.val).card ≤ nineCoreDegree k i +
      (if i ∈ atlasMaskOfNat 9 code.val then 1 else 0))

open Classical in
theorem nine_core_candidate_rows_cover {k : Fin 1897} {R : Finset (Fin 9)} {code : Fin 512}
    (hMem : code ∈ nineSmallRowCodes) (hCode : atlasMaskOfNat 9 code.val = R)
    (hInd : AtlasIndependentMask (atlasGraphAtNine k) R)
    (hDegree : ∀ i, R.card ≤ (atlasGraphAtNine k).degree i + (if i ∈ R then 1 else 0)) :
    code ∈ nineCoreCandidateRows k := by
  simp only [nineCoreCandidateRows,List.mem_filter,decide_eq_true_eq]
  refine ⟨hMem,?_⟩
  rw [hCode]
  refine ⟨hInd,?_⟩
  intro i
  rw [nine_core_degree_eq]
  exact hDegree i

open Classical in
theorem original_three_marks_in_nine_candidate_rows {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    let U := H \ M
    M.card = 3 →
    ∃ (r : Fin 67) (k : Fin 1897) (e : Fin 9 ↪ Fin 67)
      (R : Finset (Fin 9)) (code : Fin 512),
      code ∈ nineCoreCandidateRows k ∧ r ∈ U ∧ univ.map e = U.erase r ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      (∀ i, i ∈ R ↔ Bare G r (e i)) ∧
      R.card = bareContacts G U r ∧
      (∀ v ∈ U, R.card ≤ bareContacts G U v) ∧
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) ∧ atlasMaskOfNat 9 code.val = R := by
  intro H M U hm
  obtain ⟨r,k,e,R,code,hMem,hr,he,hCore,hRow,hCard,hMin,hInd,hIso,hCode,hDegree⟩ :=
    original_three_marks_in_nine_small_row_catalogue hG hc hn ha hm
  exact ⟨r,k,e,R,code,nine_core_candidate_rows_cover hMem hCode hInd hDegree,
    hr,he,hCore,hRow,hCard,hMin,hIso,hCode⟩

#print axioms nine_core_degree_eq
#print axioms nine_core_candidate_rows_cover
#print axioms original_three_marks_in_nine_candidate_rows
end Erdos151.Order67.HighCut
