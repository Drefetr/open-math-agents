import Order67ThirteenHighElevenLowWordProjection

/-! Interpret a certificate on arbitrary labels of the actual thirteen highs. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open RankTenJoint (selectedLabels)
open RankTwelveSupport (setWord setWord_test RowsFor pop13_correct bitCount_setWord bitCount_degree sumBelow_eq_fin encodeRow_lt)
open RankElevenLowIncidence (Weights MaskAllowed indicator minSpokes)
open scoped Classical

noncomputable def fromLabels {α : Type} (e : Fin 13 ↪ Fin 67) (f : Fin 13 → α) (zero : α) (x : Fin 67) : α :=
  if h : ∃ i, e i = x then f h.choose else zero

theorem fromLabels_apply {α : Type} (e : Fin 13 ↪ Fin 67) (f : Fin 13 → α) (zero : α) (j : Fin 13) :
    fromLabels e f zero (e j) = f j := by
  unfold fromLabels
  rw [dif_pos (show ∃ i, e i = e j from ⟨j,rfl⟩)]
  congr 1
  apply e.injective
  exact (show ∃ i, e i = e j from ⟨j,rfl⟩).choose_spec

noncomputable def toWeights (e : Fin 13 ↪ Fin 67) (c : Certificate) : Weights where
  base := fromLabels e (fun j => row c.base j) 0
  credit := fromLabels e (fun j => c.credit j) 0
  pay := fun x M => fromLabels e (fun j => pay c j (setWord (selectedLabels e M))) 0 x
  cap := c.cap

theorem physical_mask_word {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {c : Certificate}
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hRows : RowsFor (fun i => row c.graph i) F) (hm : MaskAllowed G H M)
    (hChecked : ∀ s < 8192, lowMaskOK c s = true) :
    lowScore c (setWord (selectedLabels e M)) ≤ c.cap := by
  let A := selectedLabels e M
  have hMap : A.map e = M := labels_map_of_subset hImage hm.1
  have hCard : A.card = M.card := by rw [← hMap,card_map]
  have hI := RankTwelveSupport.wordIndependent_of_set hRows (S := A) (fun i hi j hj he =>
    hm.2.2 (e i) (mem_filter.mp hi).2 (e j) (mem_filter.mp hj).2 ((hAdj i j).mp he))
  have h := hChecked (setWord A) (encodeRow_lt _)
  simpa [lowMaskOK,hI,pop13_correct,bitCount_setWord,hCard,Nat.not_lt.mpr hm.2.1] using h

theorem original_low_score {H Y M : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67} {c : Certificate}
    (hImage : univ.map e = H) (hYH : Y ⊆ H) (hY : c.nines = setWord (selectedLabels e Y)) :
    let w := toWeights e c
    (∑ j ∈ H, (w.base j : ℤ) * indicator j M) + (∑ i ∈ Y, (w.pay i M : ℤ)) =
      (lowScore c (setWord (selectedLabels e M)) : ℤ) := by
  intro w
  let A := selectedLabels e M
  let B := selectedLabels e Y
  have hB : B.map e = Y := labels_map_of_subset hImage hYH
  have hAt (j : Fin 13) : j ∈ A ↔ e j ∈ M := by simp [A,selectedLabels]
  have hBase (j : Fin 13) : w.base (e j) = row c.base j :=
    fromLabels_apply e (fun k => row c.base k) 0 j
  have hPay (j : Fin 13) : w.pay (e j) M = pay c j (setWord A) :=
    fromLabels_apply e (fun k => pay c k (setWord A)) 0 j
  change _ = (sumBelow (fun j => (if (setWord A).testBit j then row c.base j else 0) +
    (if c.nines.testBit j then pay c j (setWord A) else 0)) 13 : ℤ)
  rw [sumBelow_eq_fin,sum_add_distrib,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,← hImage,← hB,sum_map,sum_map]
  simp only [hBase,hPay,hY,setWord_test,hAt,Nat.cast_ite,Nat.cast_zero,indicator,mul_ite,mul_one,mul_zero]
  congr 1
  rw [← sum_filter]
  simp [B]

#print axioms fromLabels_apply
#print axioms physical_mask_word
#print axioms original_low_score

theorem original_lower_score {G : SimpleGraph (Fin 67)} {H Y : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {c : Certificate}
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hRows : RowsFor (fun i => row c.graph i) F) (hYH : Y ⊆ H)
    (hY : c.nines = setWord (selectedLabels e Y)) :
    let w := toWeights e c
    (∑ j ∈ H, (w.base j : ℤ) * minSpokes G H Y j) + (∑ i ∈ Y, w.credit i) = lowerScore c := by
  intro w
  let B := selectedLabels e Y
  have hB : B.map e = Y := labels_map_of_subset hImage hYH
  have hd (j : Fin 13) : pop13 (row c.graph j.val) = bareContacts G H (e j) := by
    rw [pop13_correct,bitCount_degree hRows]
    exact (RankTenJoint.labeled_contacts hAdj univ j).trans (by rw [hImage])
  have hBase (j : Fin 13) : w.base (e j) = row c.base j :=
    fromLabels_apply e (fun k => row c.base k) 0 j
  have hCredit (j : Fin 13) : w.credit (e j) = c.credit j :=
    fromLabels_apply e (fun k => c.credit k) 0 j
  have hBit (j : Fin 13) : c.nines.testBit j.val = true ↔ e j ∈ Y := by
    simp [hY,setWord_test,selectedLabels]
  unfold lowerScore
  congr 1
  · rw [← hImage,sum_map,sumBelow_eq_fin,Int.ofNat_eq_natCast,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    rw [hBase,hd,hImage]
    unfold minSpokes
    simp only [hBit,Nat.cast_mul,Int.ofNat_eq_natCast]
  · rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range]
    rw [← hB,sum_map]
    simp only [hCredit,← sum_filter,hY,setWord_test]
    congr 1
    ext j
    simp [B]

#print axioms original_lower_score
end Erdos151.Order67.RankElevenLowWord
