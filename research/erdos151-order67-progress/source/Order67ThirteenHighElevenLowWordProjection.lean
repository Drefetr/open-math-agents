import Order67ThirteenHighElevenLowWordChecker
import Order67ThirteenHighElevenWeightedLowCertificate
import Order67ThirteenHighTenJointProjection
import Order67ThirteenHighTwelveWordMaximum

/-! Transport the original graph's selected highs and numerical probe budget to thirteen labels. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open RankTwelveSupport (RowsFor setWord setWord_test bitCount_setWord bitCount_eq_card bitCount_contacts bitCount_degree
  pop13_correct sumBelow_eq_fin)
open RankElevenLowIncidence (omitted spent need Feasible)
open RankTenJoint (selectedLabels)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H S Y : Finset (Fin 67)}
variable {e : Fin 13 ↪ Fin 67} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
variable {c : Certificate}

theorem labels_map_of_subset (hImage : univ.map e = H) (hSH : S ⊆ H) :
    (selectedLabels e S).map e = S := by
  rw [RankTenJoint.selectedLabels_map hImage,inter_eq_left.mpr hSH]

theorem labeled_nonnine_count {A B : Finset (Fin 13)} :
    pop13 (setWord A &&& (8191 ^^^ setWord B)) = (A \ B).card := by
  rw [pop13_correct,bitCount_eq_card]
  apply congrArg card
  ext j
  have hbit : Nat.testBit 8191 j.val = true :=
    (Nat.testBit_two_pow_sub_one 13 j.val).trans (decide_eq_true j.isLt)
  simp only [mem_filter,mem_univ,true_and,Nat.testBit_and,Nat.testBit_xor,hbit,
    Bool.and_eq_true,Bool.true_xor,Bool.not_eq_true',mem_sdiff]
  rw [setWord_test]
  simp [← setWord_test B j]

theorem original_row_allowed (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hRows : RowsFor (fun i => row c.graph i) F)
    (hY : c.nines = setWord (selectedLabels e Y)) (hYH : Y ⊆ H)
    (i : Fin 13) (n : ℕ) (hf : Feasible G H Y (e i) S n) :
    let s := setWord (selectedLabels e S)
    independent c.graph s = true ∧ rowAllowed c s i n = true := by
  intro s
  obtain ⟨hSH,hInd,hi,hCard,_,hLost,hGrow,hSpent⟩ := hf
  let A := selectedLabels e S
  let B := selectedLabels e Y
  have ham : A.map e = S := labels_map_of_subset hImage hSH
  have hbm : B.map e = Y := labels_map_of_subset hImage hYH
  have hc (j : Fin 13) : contacts c s j = bareContacts G S (e j) := by
    change pop13 (row c.graph j.val &&& setWord A) = _
    rw [pop13_correct,bitCount_contacts hRows]
    exact (RankTenJoint.labeled_contacts hAdj A j).trans (by rw [ham])
  have hdeg : pop13 (row c.graph i.val) = bareContacts G H (e i) := by
    rw [pop13_correct,bitCount_degree hRows]
    exact (RankTenJoint.labeled_contacts hAdj univ i).trans (by rw [hImage])
  have ha : pop13 s = S.card := by
    rw [pop13_correct,bitCount_setWord]
    exact (card_map (f := e) (s := A)).symm.trans (congrArg card ham)
  have hdiff : pop13 (s &&& (8191 ^^^ c.nines)) = (S \ Y).card := by
    rw [hY,labeled_nonnine_count]
    change (A \ B).card = _
    rw [← card_map (f := e) (s := A \ B),Finset.map_sdiff,ham,hbm]
  have hmap : ((univ \ A).erase i).map e = omitted H S (e i) := by
    rw [map_erase,Finset.map_sdiff,hImage,ham]
    rfl
  have hsum : sumBelow (fun j => if i.val = j || s.testBit j then 0 else contacts c s j-2) 13 =
      ∑ j ∈ omitted H S (e i), (bareContacts G S j-2) := by
    rw [sumBelow_eq_fin,← hmap,sum_map]
    simp only [Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,s,setWord_test,hc,sum_ite,sum_const_zero,zero_add]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp [A,ne_comm]
  have hNeed : retainedCount c s i n = need G (e i) S n := by
    unfold retainedCount need
    rw [hc]
  have hCost : allowance c s i n = spent G H Y S (e i) n := by
    unfold allowance spent
    rw [hdiff,hsum,hNeed,hc]
  have hbit : s.testBit i.val = false := Bool.eq_false_iff.mpr fun h =>
    hi (mem_filter.mp ((setWord_test _ _).mp h)).2
  refine ⟨RankTwelveSupport.wordIndependent_of_set hRows (fun x hx y hy he =>
    hInd (e x) (mem_filter.mp hx).2 (e y) (mem_filter.mp hy).2 ((hAdj x y).mp he)),?_⟩
  simp [rowAllowed,hbit,ha,hdeg,hc,hCost,hCard,hLost,hGrow,hSpent]

#print axioms labels_map_of_subset
#print axioms labeled_nonnine_count
#print axioms original_row_allowed
end Erdos151.Order67.RankElevenLowWord
