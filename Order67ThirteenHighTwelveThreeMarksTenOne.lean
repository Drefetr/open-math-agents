import Order67ThirteenHighTwelvePositiveTrace
import Order67ThirteenHighTwelvePositiveSparseTraces
import Order67ThirteenHighTwelvePositiveLargeGradeCut
import Order67ThirteenHighTwelveMarkedCutPrefix
import Order67ThirteenHighTwelveThreeMarkMaximumWidth

/-! Apply the first positive-mark rooted replay to the original grade-ten, one-spoke graph. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

private theorem one_core_star_rows : ∀ j : Fin 12,
    packedMask 37191016277639168 j.val = (if j.val < 3 then 0 else 1) := by decide +kernel

theorem three_marks_no_grade_ten_one_spoke {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (h : AfterIsolation.Conclusion G H) (hThree : (H.filter (fun z => spokes G H z = 8)).card = 3)
    {x : Fin 67} (hxH : x ∈ H) (hb : bareDegree G x = 10) (hc : spokes G H x = 1) : False := by
  let M := H.filter (fun z => spokes G H z = 8)
  have hCount : M.card = 3 := hThree
  obtain ⟨r,w,hw,B,m,e,u,hEq,_,_,hR,_,hm,hBound,hImg,hX,hAdj,hOut,_,hIn⟩ :=
    positive_large_grade_root_cut hH h hxH hb.ge (show 1 ≤ M.card by omega)
  change r+M.card+bareDegree G x = 13+spokes G H x at hEq
  have hr : r = 1 := by omega
  subst r
  have hw12 : w = 12 := by omega
  subst w
  have hu : u = 0 := Subsingleton.elim _ _
  subst u
  obtain ⟨hp,hBits⟩ := three_marks_sorted_cut_word hw hR (filter_subset _ _) hCount hm hBound hImg hOut hIn
  have hMask (j : Fin 12) : m j = packedMask 37191016277639168 j.val := by
    rw [one_core_star_rows]
    split
    next hj => exact (hp j).mpr hj
    next hj =>
      have hn := mt (hp j).mp hj
      have hB := hBound j
      change m j < 2 at hB
      omega
  let a := packedCutRows 1 0 37191016277639168
  have hRows : RowsFor (fun i => row a i) (indexedCut hw B m) := by
    apply cutWords_correct
    · intro i j
      rw [unpackMasks,row_ofFn _ i]
      have hj : i = j := Subsingleton.elim _ _
      subst j
      simp [packedMask,B.irrefl]
    · intro j
      rw [unpackMasks,row_ofFn _ j,hMask]
  have hxG : bareDegree G (e (cutIndex hw (.inl (0 : Fin 1)))) = 10 := by rw [hX,hb]
  have ht := positive_trace_sound ctx hH ha hHigh h (AfterIsolation.three_marks_high_grade_cap ctx hH ha hP h hThree)
    hImg hAdj hRows hxG hBits [1]
  change positivePackedTrace 1 0 37191016277639168 [1] = false at ht
  rw [positive_sparse_trace_0] at ht
  contradiction

#print axioms three_marks_no_grade_ten_one_spoke
end Erdos151.Order67.RankTwelveSupport
