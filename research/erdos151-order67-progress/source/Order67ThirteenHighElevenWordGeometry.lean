import Order67ThirteenHighElevenLowWordProjection
import Order67ThirteenHighElevenWordRowPayments

/-! Transport the omitted labels, physical root contacts and residual allowances. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open RankTwelveSupport (RowsFor setWord setWord_test bitCount_setWord bitCount_eq_card bitCount_contacts bitCount_degree
  pop13_correct sumBelow_eq_fin encodeRow_lt)
open RankElevenLowIncidence (omitted spent need Feasible)
open RankTenJoint (selectedLabels)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H S Y : Finset (Fin 67)}
variable {e : Fin 13 ↪ Fin 67} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
variable {c : Certificate}

theorem original_row_geometry (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hRows : RowsFor (fun i => row c.graph i) F)
    (hY : c.nines = setWord (selectedLabels e Y)) (hYH : Y ⊆ H)
    (i : Fin 13) (n : ℕ) (hSH : S ⊆ H) :
    let s := setWord (selectedLabels e S)
    (∀ j : Fin 13, contacts c s j = bareContacts G S (e j)) ∧
    pop13 s = S.card ∧ retainedCount c s i n = need G (e i) S n ∧
    allowance c s i n = spent G H Y S (e i) n := by
  intro s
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
  exact ⟨hc,ha,hNeed,hCost⟩

theorem outside_labels_map (e : Fin 13 ↪ Fin 67) (S : Finset (Fin 67)) (i : Fin 13) :
    (((univ \ selectedLabels e S).erase i).map Fin.valEmbedding) =
      outsideLabels (setWord (selectedLabels e S)) i.val := by
  ext n
  by_cases hn : n < 13
  · let j : Fin 13 := ⟨n,hn⟩
    change Fin.valEmbedding j ∈ ((univ \ selectedLabels e S).erase i).map Fin.valEmbedding ↔ j.val ∈ _
    rw [mem_map' (f := Fin.valEmbedding)]
    simp only [mem_erase,mem_sdiff,mem_univ,true_and,outsideLabels,mem_filter,mem_range,
      j.isLt]
    rw [show (j.val ≠ i.val) ↔ j ≠ i from not_congr (show j.val = i.val ↔ j = i from Fin.val_inj)]
    apply and_congr_right
    intro _
    rw [Bool.eq_false_iff]
    exact (not_congr (setWord_test (selectedLabels e S) j)).symm
  · apply iff_of_false
    · rintro h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h
      exact hn j.isLt
    · exact fun h => hn (mem_range.mp (mem_filter.mp h).1)

theorem projected_words_disjoint (e : Fin 13 ↪ Fin 67) {S M : Finset (Fin 67)} (hd : Disjoint M S) :
    setWord (selectedLabels e S) &&& setWord (selectedLabels e M) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hn : n < 13
  · let i : Fin 13 := ⟨n,hn⟩
    change ((setWord (selectedLabels e S)).testBit i.val && (setWord (selectedLabels e M)).testBit i.val) = false
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨hs,hm⟩ := Bool.and_eq_true_iff.mp h
    exact disjoint_left.mp hd (mem_filter.mp ((setWord_test _ _).mp hm)).2 (mem_filter.mp ((setWord_test _ _).mp hs)).2
  · have hLt : setWord (selectedLabels e S) < 2^n :=
      (encodeRow_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 13 ≤ n))
    simp [Nat.testBit_lt_two_pow hLt]

#print axioms original_row_geometry
#print axioms outside_labels_map
#print axioms projected_words_disjoint
end Erdos151.Order67.RankElevenLowWord
