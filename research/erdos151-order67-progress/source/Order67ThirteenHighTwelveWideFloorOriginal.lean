import Order67ThirteenHighTwelveWideMarkedSupport
import Order67ThirteenHighTwelveWideFloorMenu
import Order67ThirteenHighTwelveMaskAllowedFromGraph
import Order67ThirteenHighTwelvePackedRowsCorrect
import Order67ThirteenHighTwelveRowFlagCount

/-! A positive-mark independent high set gives a genuine sorted cut that must survive every floor trace. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem mark_word_from_cut_prefix {r w q : Nat} (hw : r+w=13) (hq : q ≤ w)
    {e : Fin 13 ↪ Fin 67} {M : Finset (Fin 67)}
    (hOut : ∀ i : Fin r, e (cutIndex hw (.inl i)) ∉ M)
    (hIn : ∀ j : Fin w, e (insideLabel hw j) ∈ M ↔ j.val < q) :
    (2^q-1) <<< r = setWord (selectedLabels e M) := by
  apply Nat.eq_of_testBit_eq
  intro n
  have h7 (a : Nat) : (2^q-1 : Nat).testBit a = decide (a < q) :=
    Nat.testBit_two_pow_sub_one q a
  rw [Nat.testBit_shiftLeft,h7]
  by_cases hn : n < 13
  · let i : Fin 13 := ⟨n,hn⟩
    change (decide (i.val ≥ r) && decide (i.val-r < q)) = (setWord (selectedLabels e M)).testBit i.val
    apply Bool.eq_iff_iff.mpr
    rw [setWord_test]
    obtain ⟨a,ha⟩ := (cutIndex hw).surjective i
    rw [← ha]
    cases a with
    | inl j =>
      have hj : (cutIndex hw (.inl j)).val = j.val := rfl
      simp [hj,show ¬ j.val ≥ r by omega,selectedLabels,hOut j]
    | inr j =>
      have hj : (cutIndex hw (.inr j)).val = r+j.val := rfl
      have hmj : e (cutIndex hw (.inr j)) ∈ M ↔ j.val < q := hIn j
      simp [hj,selectedLabels,hmj]
  · have hBound := encodeRow_lt (fun k : Fin 13 => decide (k ∈ selectedLabels e M))
    have hLt : setWord (selectedLabels e M) < 2^n :=
      hBound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 13 ≤ n))
    simp [Nat.testBit_lt_two_pow hLt,show ¬ n-r < q by omega]

theorem wide_positive_cut_requires_floor_survivor {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (h : AfterIsolation.Conclusion G H) (hI : G.IsIndepSet I)
    {r w q : Nat} (hr : 2 ≤ r) (hr4 : r ≤ 4) (hw : r+w=13) (hW : w ≤ (I ∩ H).card)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = q) (hq : q < w) :
    ∃ (k : Fin (coreWords r).size) (rows : List Nat),
      let core := row (coreWords r) k
      WideMarkedRows q r core rows ∧ ∀ tr,
        positiveFloorTraceRejected (packedCutRows r core (packMasks rows)) ((2^q-1) <<< r) tr = false := by
  obtain ⟨k,B,m,e,hCore,hMon,hb,hImg,hAdj,hOut,hPre,hZero⟩ :=
    wide_marked_incidence_cut hH h hI hr (by omega) hw hW (hm.symm ▸ hq.le)
  rw [hm] at hPre hZero
  let core := row (coreWords r) k
  let rs := List.ofFn m
  have hTri : AtlasTriangleFree (indexedCut hw B m) := fun i j l hij hjl hli =>
    ((hAdj i j).mp hij).2 ⟨e l,((hAdj l i).mp hli).1,((hAdj j l).mp hjl).1.symm⟩
  have hSmall (j : Fin w) : m j < 32 := (hb j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 5))
  have hA : RowsFor (fun i => row (packedCutRows r core (packMasks rs)) i) (indexedCut hw B m) := by
    apply cutWords_correct
    · intro i j
      rw [unpackMasks,row_ofFn _ i]
      exact hCore i j
    · intro j
      rw [show 13-r=w by omega,unpackMasks,row_ofFn _ j]
      exact packed_ofFn_row m hSmall j
  have hFour (j : Fin w) : contacts (indexedCut hw B m) univ (insideLabel hw j) ≤ 4 := by
    rw [← indexed_cut_row_pop13 hw B m hb j]
    have hTab : ∀ v : Fin 16, pop13 v ≤ 4 := by decide +kernel
    exact hTab ⟨m j,(hb j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hr4)⟩
  refine ⟨k,rs,⟨by simp [rs]; omega,List.pairwise_ofFn.mpr (fun _ _ hij => hMon hij.le),?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨hb j,actual_cut_row_maskAllowed hw B m hb hTri hCore hFour j⟩
  · change q ≤ (List.ofFn m).count 0
    rw [List.count_eq_countP]
    change q ≤ (List.ofFn m).countP (fun v => v == 0)
    rw [MaximumCutTerra.row_flag_count_eq_card]
    have hsub : Iio (⟨q,hq⟩ : Fin w) ⊆ univ.filter (fun j : Fin w => (m j == 0) = true) := by
      intro j hj
      have hLess : j < (⟨q,hq⟩ : Fin w) := mem_Iio.mp hj
      exact mem_filter.mpr ⟨mem_univ _,beq_iff_eq.mpr (hZero j (show j.val < q from hLess))⟩
    simpa only [Fin.card_Iio] using card_le_card hsub
  · exact positive_floor_trace_sound ctx hH ha hHigh h hImg hAdj hA (mark_word_from_cut_prefix hw hq.le hOut hPre)

#print axioms wide_positive_cut_requires_floor_survivor
end Erdos151.Order67.RankTwelveSupport
