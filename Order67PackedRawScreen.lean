import Order67HighMaskCode
import Order67LabelledGlobalRaw
import Order67LabelledRawScreen

/-! Numeric high-support enumeration and checked local and global raw budgets. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def allIndependentFrom (L : DegreeSixLabel) (accept : Nat → Bool) :
    List (Fin 14) → Nat → Bool
  | [], m => accept m
  | v :: vs, m => allIndependentFrom L accept vs m &&
      (if (m &&& L.mask v) == 0 then allIndependentFrom L accept vs (m ||| 2 ^ v.val) else true)

private theorem allIndependentFrom_sound (L : DegreeSixLabel) (accept : Nat → Bool)
    (vs : List (Fin 14)) (chosen rest : Finset (Fin 14))
    (hSub : ∀ v ∈ rest, v ∈ vs)
    (hInd : ∀ i ∈ chosen ∪ rest, ∀ j ∈ chosen ∪ rest, j ∉ L.neighbors i)
    (hCheck : allIndependentFrom L accept vs (rootMaskCode chosen) = true) :
    accept (rootMaskCode (chosen ∪ rest)) = true := by
  induction vs generalizing chosen rest with
  | nil =>
      have hEmpty : rest = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        simpa using hSub v hv
      simpa [hEmpty, allIndependentFrom] using hCheck
  | cons v tail ih =>
      simp only [allIndependentFrom, Bool.and_eq_true] at hCheck
      by_cases hv : v ∈ rest
      · have hSubErase (y : Fin 14) (hy : y ∈ rest.erase v) : y ∈ tail :=
          (List.mem_cons.mp (hSub y (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)
        have hDis : Disjoint chosen (maskFinset (L.mask v)) :=
          Finset.disjoint_left.mpr fun j hj => hInd v (mem_union_right _ hv) j (mem_union_left _ hj)
        have hUnion : insert v chosen ∪ rest.erase v = chosen ∪ rest := by
          ext j
          by_cases hj : j = v
          · subst j; simp [hv]
          · simp [hj]
        have hStep : allIndependentFrom L accept tail (rootMaskCode (insert v chosen)) = true := by
          simpa only [rootMaskCode_and_eq_zero hDis, beq_self_eq_true, Bool.true_eq, if_true,
            rootMaskCode_insert] using hCheck.2
        rw [← hUnion]
        exact ih (insert v chosen) (rest.erase v) hSubErase (hUnion.symm ▸ hInd) hStep
      · exact ih chosen rest (fun y hy => (List.mem_cons.mp (hSub y hy)).resolve_left
          (fun he => hv (he ▸ hy))) hInd hCheck.1

private def allIndependentHighMasks (L : DegreeSixLabel) (accept : Nat → Bool) : Bool :=
  allIndependentFrom L accept (List.finRange 14) 0

private theorem allIndependentHighMasks_sound {L : DegreeSixLabel} {accept : Nat → Bool}
    (hCheck : allIndependentHighMasks L accept = true) {S : Finset (Fin 14)}
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i) : accept (rootMaskCode S) = true := by
  simpa only [empty_union] using allIndependentFrom_sound L accept (List.finRange 14) ∅ S
    (fun j _ => List.mem_finRange j) (by simpa only [empty_union] using hInd)
    (by simpa only [rootMaskCode_empty, allIndependentHighMasks] using hCheck)

private def prefixBitCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (m.testBit 0).toNat + prefixBitCount n (m >>> 1)

private theorem prefixBitCount_eq (n m : Nat) :
    prefixBitCount n m = (List.finRange n).countP (fun i => m.testBit i.val) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      rw [prefixBitCount, ih, List.finRange_succ, List.countP_cons, List.countP_map]
      by_cases hb : m % 2 = 1 <;>
        simp [Nat.testBit_shiftRight, Nat.add_comm, Bool.toNat, Function.comp_def, hb]

private theorem prefixBitCount_add (a b m : Nat) :
    prefixBitCount (a + b) m = prefixBitCount a m + prefixBitCount b (m >>> a) := by
  induction a generalizing m with
  | zero => simp [prefixBitCount]
  | succ a ih =>
      rw [show a + 1 + b = a + b + 1 by omega, prefixBitCount, ih, prefixBitCount]
      simp [← Nat.shiftRight_add, Nat.add_comm, Nat.add_left_comm]

private def nibbleBitCount (m : Nat) : Nat :=
  (0x4332322132212110 >>> (4 * (m % 16))) % 16

private theorem nibbleBitCount_eq (m : Nat) : nibbleBitCount m = prefixBitCount 4 m := by
  have hFinite : ∀ i : Fin 16, nibbleBitCount i.val = prefixBitCount 4 i.val := by decide +kernel
  have hTrunc : prefixBitCount 4 (m % 16) = prefixBitCount 4 m := by
    simp only [prefixBitCount_eq]
    congr 1
    funext i
    exact (Nat.testBit_mod_two_pow m 4 i.val).trans (by simp [i.isLt])
  have ht := hFinite ⟨m % 16, Nat.mod_lt _ (by decide)⟩
  simpa [nibbleBitCount, Nat.mod_mod, hTrunc] using ht

private def width (m : Nat) : Nat :=
  nibbleBitCount m + nibbleBitCount (m >>> 4) + nibbleBitCount (m >>> 8) + prefixBitCount 2 (m >>> 12)

private theorem width_eq_card (m : Nat) : width m = (maskFinset (n := 14) m).card := by
  have hWidth : width m = prefixBitCount 14 m := by
    simp only [width, nibbleBitCount_eq]
    rw [show 14 = 4 + 10 by decide, prefixBitCount_add, show 10 = 4 + 6 by decide,
      prefixBitCount_add, show 6 = 4 + 2 by decide, prefixBitCount_add]
    simp [← Nat.shiftRight_add, Nat.add_assoc]
  simpa only [hWidth, prefixBitCount_eq, maskFinset, List.toFinset_finRange, Bool.decide_coe] using
    (List.nodup_finRange 14).card_eq_countP (P := fun i => m.testBit i.val = true) |>.symm

private def selectedGradeSum (grade : Fin 14 → Nat) (m : Nat) : Nat :=
  (((List.finRange 14).filter fun i => m.testBit i.val).map grade).sum

private theorem list_sum_filter_eq (p : Fin 14 → Bool) (f : Fin 14 → Nat) :
    (((List.finRange 14).filter p).map f).sum = ∑ i ∈ univ.filter (fun j => p j = true), f i := by
  rw [← List.sum_toFinset _ (List.Nodup.filter p (List.nodup_finRange 14))]
  simp only [List.toFinset_filter, List.toFinset_finRange]

private theorem selectedGradeSum_eq (grade : Fin 14 → Nat) (m : Nat) :
    selectedGradeSum grade m = ∑ i ∈ maskFinset m, grade i :=
  list_sum_filter_eq _ _

private def crossings (L : DegreeSixLabel) (i : Fin 14) (m : Nat) : Nat :=
  width (L.mask i &&& m)

private theorem crossings_eq (L : DegreeSixLabel) (i : Fin 14) (m : Nat) :
    crossings L i m = L.crossings i (maskFinset m) := by
  rw [crossings, width_eq_card, DegreeSixLabel.crossings]
  congr 1
  ext j
  simp [DegreeSixLabel.neighbors, Nat.testBit_and, Bool.and_eq_true]

private def excess (L : DegreeSixLabel) (center : Option (Fin 14)) (m : Nat) : Nat :=
  (((List.finRange 14).filter fun i => !m.testBit i.val && decide (some i ≠ center)).map
    fun i => crossings L i m - 2).sum

private theorem excess_some_eq (L : DegreeSixLabel) (i : Fin 14) (m : Nat) :
    excess L (some i) m = L.excess i (maskFinset m) := by
  rw [excess, list_sum_filter_eq, DegreeSixLabel.excess]
  have hFilter : (univ : Finset (Fin 14)).filter
      (fun j => !m.testBit j.val && decide (some j ≠ some i)) = (univ \ maskFinset m).erase i := by
    ext j
    simp [Bool.and_eq_true, and_comm]
  simp only [hFilter, crossings_eq]

private theorem excess_none_eq (L : DegreeSixLabel) (m : Nat) :
    excess L none m = ∑ j ∈ univ \ maskFinset m, (((maskFinset m) ∩ L.neighbors j).card - 2) := by
  rw [excess, list_sum_filter_eq]
  have hFilter : (univ : Finset (Fin 14)).filter
      (fun j => !m.testBit j.val && decide (some j ≠ none)) = univ \ maskFinset m := by
    ext j
    simp
  simp only [hFilter, crossings_eq, DegreeSixLabel.crossings, inter_comm]

def packedGrade (U : DegreeSixLabel) (i : Fin 14) : Nat :=
  width (U.mask i) + U.spokes i

@[simp] theorem packedGrade_eq (U : DegreeSixLabel) (i : Fin 14) : packedGrade U i = U.grade i := by
  rw [packedGrade, width_eq_card]
  rfl

/-- Check the raw floor at one local center using numeric masks. -/
def packedGradeRawCheck (U : DegreeSixLabel) (x : Fin 14) (grade : Nat) : Bool :=
  allIndependentHighMasks U fun S =>
    if S.testBit x.val then true else
      let w := width S
      let p := crossings U x S
      (List.range (13 - grade)).all fun m => decide (
        width (U.mask x) ≤ p + m ∧ w ≤ p + 2 * m →
          5 * (grade + m - w) + selectedGradeSum (packedGrade U) S <
          degreeSixFloor (grade + m - 9) + (grade - m - 2) + excess U (some x) S)

/-- Check the raw floor for an independent global XII using numeric masks. -/
def packedGlobalRawCheck (U : DegreeSixLabel) : Bool :=
  allIndependentHighMasks U fun S =>
    let w := width S
    decide (w ≤ 12 → 5 * (12 - w) + selectedGradeSum (packedGrade U) S < 84 + excess U none S)

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

theorem packedGradeRawCheck_no_center {L U : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} (hAdj : U.neighbors = L.neighbors) (hCap : ∀ i, L.grade i ≤ U.grade i)
    (hSpokes : ∀ i, L.spokes i ≤ 8) {grade : Nat} (hMin : 9 ≤ grade)
    (hCheck : packedGradeRawCheck U x grade = true) : L.grade x ≠ grade := by
  intro hGrade
  obtain ⟨m, S, hm, hInd, hOut, hRet, hWidth, hRaw⟩ :=
    exists_labelled_local_raw_candidate h hAdj hCap hSpokes hMin hGrade
  have hTest := allIndependentHighMasks_sound hCheck hInd
  simp only [rootMaskCode_testBit, decide_eq_false hOut, Bool.false_eq_true, if_false] at hTest
  have hNum := of_decide_eq_true (List.all_eq_true.mp hTest m (List.mem_range.mpr hm))
  simp only [width_eq_card, crossings_eq, selectedGradeSum_eq, maskFinset_rootMaskCode,
    packedGrade_eq, excess_some_eq] at hNum
  exact (not_le_of_gt (hNum ⟨hRet, hWidth⟩)) hRaw

theorem packedGlobalRawCheck_sound {U : DegreeSixLabel} {S : Finset (Fin 14)}
    (hCheck : packedGlobalRawCheck U = true) (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ U.neighbors i)
    (hWidth : S.card ≤ 12) (hRaw : 84 + (∑ j ∈ univ \ S, ((S ∩ U.neighbors j).card - 2)) ≤
      5 * (12 - S.card) + ∑ i ∈ S, U.grade i) : False := by
  have hTest := of_decide_eq_true (allIndependentHighMasks_sound hCheck hInd)
  simp only [width_eq_card, selectedGradeSum_eq, excess_none_eq, maskFinset_rootMaskCode,
    packedGrade_eq] at hTest
  exact (not_le_of_gt (hTest hWidth)) hRaw

end Erdos151.Order67
