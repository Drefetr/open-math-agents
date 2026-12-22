import Order67ThirteenHighTwelvePositiveMenus
import Order67ThirteenHighTwelveRowFlagCount
import Order67ThirteenHighTwelveMaskAllowedFromGraph
import Order67ThirteenHighTwelvePositiveTrace
import Order67ThirteenHighTwelvePositiveLargeGradeCut
import Order67ThirteenHighTwelveMarkedCutPrefix
import Order67ThirteenHighTwelveThreeMarkMaximumWidth
import Order67ThirteenHighTwelvePackedRowsCorrect
import Order67ThirteenHighTwelveCoreWords

/-! Every actual three-mark grade-ten root needs a surviving replay on a fully labelled core with at most five vertices. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical
set_option maxHeartbeats 1600000

def positiveCoreWords (r : Nat) : Array Nat := if r = 1 then #[0] else coreWords r

theorem positive_core_has_words {r : Nat} (hl : 1 ≤ r) (ht : r ≤ 5) {B : SimpleGraph (Fin r)}
    (hB : B ∈ positiveCoreList r) : ∃ k : Fin (positiveCoreWords r).size, ∀ i j : Fin r,
    (packedMask (row (positiveCoreWords r) k) i.val).testBit j.val = true ↔ B.Adj i j := by
  by_cases hr : r = 1
  · subst r
    refine ⟨⟨0,by decide⟩,?_⟩
    intro i j
    have he : i = j := Subsingleton.elim _ _
    subst j
    simp [positiveCoreWords,row,packedMask,B.irrefl]
  · have hs : B ∈ smallCoreList r := by
      interval_cases r <;> exact hB
    rw [show positiveCoreWords r = coreWords r by simp [positiveCoreWords,hr]]
    exact core_words_cover (by omega : 2 ≤ r) ht hs

theorem positive_row_compatible {r w core : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (hb : ∀ j, m j < 2^r)
    (hTri : AtlasTriangleFree (indexedCut hw B m))
    (hCore : ∀ i j : Fin r, (packedMask core i.val).testBit j.val = true ↔ B.Adj i j)
    (u : Fin r) (j : Fin w) (hU : (m j).testBit u.val = true) : rootCompatibleMask r core u (m j) = true := by
  have hnone : anyBelow (fun i => (m j).testBit i && decide ((packedMask core i &&& m j) ≠ 0)) r = false := by
    apply anyBelow_eq_false
    intro i hi
    by_cases hiBit : (m j).testBit i = true
    · have hAnd : (packedMask core i &&& m j) = 0 := by
        by_contra hn
        obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero hn
        have hboth : (packedMask core i).testBit k = true ∧ (m j).testBit k = true := by
          simpa [Nat.testBit_and, Bool.and_eq_true] using hk
        have hkR : k < r := by
          by_contra hkn
          have hp : 2^r ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb j) hp)
          rw [hf] at hboth
          simp at hboth
        have hEdge : B.Adj ⟨i,hi⟩ ⟨k,hkR⟩ := (hCore _ _).mp hboth.1
        exact indexed_cut_row_mask_independent hw B m hTri j _ _ hEdge ⟨hiBit,hboth.2⟩
      simp [hiBit,hAnd]
    · have hf : (m j).testBit i = false := Bool.eq_false_iff.mpr hiBit
      simp [hf]
  simp only [decide_not] at hnone
  simp [rootCompatibleMask,hU,hnone]

theorem three_mark_grade_ten_requires_trace_survivor {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (h : AfterIsolation.Conclusion G H) (hThree : (H.filter (fun z => spokes G H z = 8)).card = 3)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) :
    ∃ (r : Nat) (k : Fin (positiveCoreWords r).size) (u : Fin r) (rows : List Nat),
      let core := row (positiveCoreWords r) k
      r = spokes G H x ∧ 1 ≤ r ∧ r ≤ 5 ∧
      (∀ j : Fin r, (packedMask core u.val).testBit j.val = false) ∧
      PositiveRootRows r core u rows ∧
      ∀ trace : List (Fin 13), positiveTraceRejected (packedCutRows r core (packMasks rows))
        (7 <<< r) u trace = false := by
  let M := H.filter (fun z => spokes G H z = 8)
  have hCount : M.card = 3 := hThree
  obtain ⟨r,w,hw,B,m,e,u,hEq,hR,hl,ht,hB,hm,hb,hImg,hX,hAdj,hOut,hIso,hIn⟩ :=
    positive_large_grade_root_cut hH h hxH hx10.ge (show 1 ≤ M.card by omega)
  change r + M.card + bareDegree G x = 13+spokes G H x at hEq
  change r + M.card + 2*bareDegree G x ≤ 28 at hR
  have ht5 : r ≤ 5 := by omega
  obtain ⟨k,hCore⟩ := positive_core_has_words hl ht5 hB
  let core := row (positiveCoreWords r) k
  let rs := List.ofFn m
  obtain ⟨hPre,hBits⟩ := three_marks_sorted_cut_word hw ht (filter_subset _ _) hCount hm hb hImg hOut hIn
  have hTri : AtlasTriangleFree (indexedCut hw B m) := by
    intro i j v hij hjv hvi
    exact ((hAdj i j).mp hij).2 ⟨e v,((hAdj v i).mp hvi).1,((hAdj j v).mp hjv).1.symm⟩
  have hSmall (j : Fin w) : m j < 32 := (hb j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht5)
  have hA : RowsFor (fun i => row (packedCutRows r core (packMasks rs)) i) (indexedCut hw B m) := by
    apply cutWords_correct
    · intro i j
      rw [unpackMasks,row_ofFn _ i]
      exact hCore i j
    · intro j
      have hw' : 13-r = w := by omega
      rw [hw',unpackMasks,row_ofFn _ j]
      exact packed_ofFn_row m hSmall j
  refine ⟨r,k,u,rs,(by omega),hl,ht5,fun j => Bool.eq_false_iff.mpr (mt (hCore u j).mp (hIso j)),?_,?_⟩
  · refine ⟨by simp [rs]; omega,List.pairwise_ofFn.mpr (fun a b hab => hm hab.le),?_,?_⟩
    · intro v hv
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      refine ⟨hb j,?_⟩
      by_cases hz : m j = 0
      · exact Or.inl hz
      · apply Or.inr
        apply positive_row_compatible hw B m hb hTri hCore u j
        apply (hIn j).1.mpr
        intro hMark
        obtain ⟨v,hv⟩ := Nat.exists_testBit_of_ne_zero hz
        by_cases hvR : v < r
        · rw [(hIn j).2 hMark ⟨v,hvR⟩] at hv
          contradiction
        · have hf := Nat.testBit_lt_two_pow ((hb j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ v)))
          rw [hf] at hv
          contradiction
    · have hw3 : 3 ≤ w := by omega
      have hFlag (j : Fin w) : (m j == 0) = decide (j.val < 3) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,decide_eq_true_eq,hPre j]
      change (List.ofFn m).count 0 = 3
      rw [List.count_eq_countP]
      change (List.ofFn m).countP (fun v => v == 0) = 3
      rw [MaximumCutTerra.row_flag_count_eq_card]
      have hSet : (univ.filter fun j : Fin w => (m j == 0) = true) = Iio (⟨3,by omega⟩ : Fin w) := by
        ext j
        simp [hFlag,Fin.lt_def]
      rw [hSet,Fin.card_Iio]
  · intro trace
    have hxG : bareDegree G (e (cutIndex hw (.inl u))) = 10 := by rw [hX,hx10]
    exact positive_trace_sound ctx hH ha hHigh h (AfterIsolation.three_marks_high_grade_cap ctx hH ha hP h hThree)
      hImg hAdj hA hxG hBits trace

#print axioms positive_core_has_words
#print axioms positive_row_compatible
#print axioms three_mark_grade_ten_requires_trace_survivor
end Erdos151.Order67.RankTwelveSupport
