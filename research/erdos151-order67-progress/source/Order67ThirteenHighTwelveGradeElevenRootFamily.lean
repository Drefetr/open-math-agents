import Order67ThirteenHighTwelvePositiveRootFamily
import Order67ThirteenHighTwelveGradeElevenMenus
import Order67ThirteenHighTwelveFewMarkedCutPrefix

/-! Finite rooted incidence projection for an original grade-eleven high and one or two marks. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical
set_option maxHeartbeats 1600000

theorem few_marks_grade_eleven_requires_trace_survivor {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) {q : Nat} (hq : 1 ≤ q) (hq2 : q ≤ 2)
    (h : AfterIsolation.Conclusion G H) (hMarks : (H.filter (fun z => spokes G H z = 8)).card = q)
    {x : Fin 67} (hxH : x ∈ H) (hx11 : bareDegree G x = 11) :
    ∃ (r : Nat) (k : Fin (positiveCoreWords r).size) (u : Fin r) (rows : List Nat),
      let core := row (positiveCoreWords r) k
      r + q = 2 + spokes G H x ∧ 1 ≤ r ∧ r + q ≤ 6 ∧
      (∀ j : Fin r, (packedMask core u.val).testBit j.val = false) ∧
      MarkedRootRows q r core u rows ∧
      ∀ trace : List (Fin 13), gradeElevenTraceRejected (packedCutRows r core (packMasks rows))
        ((2^q-1) <<< r) u trace = false := by
  let M := H.filter (fun z => spokes G H z = 8)
  have hCount : M.card = q := hMarks
  obtain ⟨r,w,hw,B,m,e,u,hEq,hR,hl,ht,hB,hm,hb,hImg,hX,hAdj,hOut,hIso,hIn⟩ :=
    positive_large_grade_root_cut hH h hxH (by omega) (show 1 ≤ M.card by omega)
  change r + M.card + bareDegree G x = 13+spokes G H x at hEq
  change r + M.card + 2*bareDegree G x ≤ 28 at hR
  have ht5 : r ≤ 5 := by omega
  obtain ⟨k,hCore⟩ := positive_core_has_words hl ht5 hB
  let core := row (positiveCoreWords r) k
  let rs := List.ofFn m
  obtain ⟨hPre,hBits⟩ := few_marks_sorted_cut_word hq2 hw ht (filter_subset _ _) hCount hm hb hImg hOut hIn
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
  refine ⟨r,k,u,rs,(by omega),hl,(by omega),fun j => Bool.eq_false_iff.mpr (mt (hCore u j).mp (hIso j)),?_,?_⟩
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
    · have hwq : q < w := by omega
      have hFlag (j : Fin w) : (m j == 0) = decide (j.val < q) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,decide_eq_true_eq,hPre j]
      change (List.ofFn m).count 0 = q
      rw [List.count_eq_countP]
      change (List.ofFn m).countP (fun v => v == 0) = q
      rw [MaximumCutTerra.row_flag_count_eq_card]
      have hSet : (univ.filter fun j : Fin w => (m j == 0) = true) = Iio (⟨q,hwq⟩ : Fin w) := by
        ext j
        simp [hFlag,Fin.lt_def]
      rw [hSet,Fin.card_Iio]
  · intro trace
    have hxG : bareDegree G (e (cutIndex hw (.inl u))) = 11 := by rw [hX,hx11]
    exact grade_eleven_trace_sound ctx hH ha hHigh h
      hImg hAdj hA hxG hBits trace

#print axioms few_marks_grade_eleven_requires_trace_survivor
end Erdos151.Order67.RankTwelveSupport
