import Order67ThirteenHighTwelveWordMaximum
import Order67ThirteenHighTwelveFirstWordCertificate

/-! A kernel replay with a possible grade-ten label and a rejected designated maximum. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph

local instance (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj] (p : Fin 4 → Fin 9) :
    DecidableRel (fourLeafGraph B p).Adj := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact inferInstanceAs (Decidable (B.Adj i j))
    | inr j => exact inferInstanceAs (Decidable (p j = i))
  | inr i =>
    cases j with
    | inl j => exact inferInstanceAs (Decidable (p i = j))
    | inr j => exact isFalse id

local instance (k : Fin 1897) : DecidableRel (atlasGraphAtNine k).Adj := by
  unfold atlasGraphAtNine
  infer_instance

local instance (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj] (p : Fin 4 → Fin 9) :
    DecidableRel (fourLeafFinGraph B p).Adj := by
  intro i j
  change Decidable ((fourLeafGraph B p).Adj _ _)
  infer_instance

def firstReplayParents : Fin 4 → Fin 9 := ![0,5,5,5]

private def firstCore : SimpleGraph (Fin 9) := atlasGraphOfRows #[0,0,0,0,0,192,288,288,192]

private instance : DecidableRel firstCore.Adj := by unfold firstCore; infer_instance

private def firstGraph := fourLeafFinGraph firstCore firstReplayParents

private theorem firstCore_eq : atlasGraphAtNine 5 = firstCore := by
  have h : atlasLevel9RowAt 5 = #[0,0,0,0,0,192,288,288,192] := by decide +kernel
  rw [atlasLevel9RowAt_eq_lookup 5 (by decide)] at h
  exact congrArg (atlasGraphOfRows (n := 9)) h

private instance : DecidableRel firstGraph.Adj := by unfold firstGraph; infer_instance

private theorem firstRowsCorrect : RowsFor (fun i => RankTwelveWord.row RankTwelveWord.firstRows i) firstGraph := by
  unfold RowsFor
  decide +kernel

private theorem firstCapsCorrect : ∀ i : Fin 13,
    RankTwelveWord.row RankTwelveWord.firstCaps i =
      initialCap (RankTwelveWord.pop13 (RankTwelveWord.row RankTwelveWord.firstRows i)) := by decide +kernel

theorem atlas_five_parents_zero_five_five_five :
    ¬ Feasible (fourLeafFinGraph (atlasGraphAtNine 5) firstReplayParents) := by
  have hRows : RowsFor (fun i => RankTwelveWord.row RankTwelveWord.firstRows i)
      (fourLeafFinGraph (atlasGraphAtNine 5) firstReplayParents) := by
    rw [firstCore_eq]
    exact firstRowsCorrect
  rintro ⟨g,hg,_,_,hWin⟩
  have hCap (i : Fin 13) : g i ≤ RankTwelveWord.row RankTwelveWord.firstCaps i := by
    rw [firstCapsCorrect,pop13_correct,bitCount_degree hRows]
    exact (hg i).2.2
  obtain ⟨S,hS,hL⟩ := (hWin _ hCap).1
  have ht := designated_word_of_set hRows hS hL
  rw [RankTwelveWord.first_word_maximum_rejected] at ht
  contradiction

#print axioms atlas_five_parents_zero_five_five_five

open scoped Classical in
theorem four_leaf_avoids_first_of_original {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, ElevenHighThirteen.spokes G H x ≤ 7) →
    ∃ (k : Fin 1897) (p : Fin 4 → Fin 9), Monotone p ∧
      ¬ (k = 5 ∧ p = firstReplayParents) ∧
      Feasible (fourLeafFinGraph (atlasGraphAtNine k) p) := by
  intro H hSp
  obtain ⟨k,p,hM,hF⟩ := four_leaf_feasible_of_original hG hHigh hNo hAlpha hSp
  have transport (F : SimpleGraph (Fin 13)) (D E : DecidableRel F.Adj) :
      @Feasible F D → @Feasible F E := Subsingleton.elim D E ▸ id
  refine ⟨k,p,hM,?_,transport _ _ _ hF⟩
  rintro ⟨rfl,rfl⟩
  exact atlas_five_parents_zero_five_five_five (transport _ _ _ hF)

#print axioms four_leaf_avoids_first_of_original
end Erdos151.Order67.RankTwelveSupport
