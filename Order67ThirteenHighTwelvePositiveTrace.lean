import Order67ThirteenHighTwelvePositivePacked
import Order67ThirteenHighTwelvePositiveIntervalProof
import Order67ThirteenHighTwelveCutWordReplay

/-! Sound cap-lowering on the labelled graph of the thirteen original highs with three marks. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem positive_caps_after_sound {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {a : Array ℕ}
    {M : Finset (Fin 13)} {check : RootTest} (h : RowsFor (fun i => row a i) F)
    (hCheck : ∀ c x b, positiveRootWindow a c (setWord M) x b = true → check a c x b = true) {g : Fin 13 → ℕ}
    (hWin : ∀ c : Array ℕ, (∀ i, g i ≤ row c i) → ∀ i, 7 ≤ g i → PositiveBareWindow F (fun j => row c j) M i (g i))
    (steps : List (Fin 13)) (c : Array ℕ) (hc : ∀ i, g i ≤ row c i) :
    ∀ j, g j ≤ row (capsAfter check a steps c) j := by
  induction steps generalizing c with
  | nil => exact hc
  | cons i steps ih =>
    apply ih
    intro j
    unfold lowerWord
    split
    next hLower =>
      rw [row_ofFn]
      by_cases hj : j = i
      · subst j
        simp only [eq_self,ite_true]
        have hi := hc i
        by_contra! hBig
        have hEq : g i = row c i := by omega
        have ht := hCheck c i (g i) (positive_word_of_window h (hWin c hc i (hEq ▸ hLower.1)))
        rw [hEq,hLower.2] at ht
        contradiction
      · simpa [hj] using hc j
    next => exact hc j

theorem positive_trace_sound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (h : AfterIsolation.Conclusion G H)
    (hTop : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {a : Array Nat} (hRows : RowsFor (fun i => row a i) F)
    {root : Fin 13} (hTen : bareDegree G (e root) = 10)
    {marks : Nat} (hMarks : marks = setWord (selectedLabels e (H.filter fun z => spokes G H z = 8)))
    (trace : List (Fin 13)) : positiveTraceRejected a marks root trace = false := by
  let M := selectedLabels e (H.filter fun z => spokes G H z = 8)
  let grade (i : Fin 13) := bareDegree G (e i)
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a trace (positiveCapArray a marks)
  have hMem (i : Fin 13) : e i ∈ H := by rw [← hImage]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hd (i : Fin 13) : pop13 (row a i) = bareContacts G H (e i) :=
    ((pop13_correct _).trans (bitCount_degree hRows i)).trans
      (projected_contacts (J := H) hImage hAdj i).2
  have hBit (i : Fin 13) : marks.testBit i.val = true ↔ spokes G H (e i) = 8 := by
    rw [hMarks,setWord_test]
    simp [selectedLabels,hMem i]
  have hInit (i : Fin 13) : grade i ≤ row (positiveCapArray a marks) i := by
    rw [positiveCapArray,row_ofFn,hd]
    change bareDegree G (e i) ≤ _
    split
    next hh => exact (AfterIsolation.marked_grade h (e i) (hMem i) ((hBit i).mp hh)).le
    next hh =>
      have hNot := mt (hBit i).mpr hh
      have hCut := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
      have hG := (h.2 (e i) (hMem i)).2
      have hT := hTop _ (hMem i)
      have h8 := ctx.spokesCap (e i) (hMem i)
      unfold positiveTenCap
      apply le_min (by omega)
      split <;> omega
  have hAfter : ∀ i, grade i ≤ row c i := positive_caps_after_sound (M := M) hRows
    (fun ca x b hp => positive_fast_of_word marks x b (hMarks.symm ▸ hp))
    (fun ca hc => positive_bare_window_of_original ctx hH ha
      (fun x hx => (by decide : 5 ≤ 6).trans (hHigh x hx)) hImage hAdj hc) trace _ hInit
  have hFloor (i : Fin 13) : max (if marks.testBit i then 8 else 6) (pop13 (row a i)) ≤ grade i := by
    rw [hd]
    apply max_le
    · split
      next hh => exact (AfterIsolation.marked_grade h (e i) (hMem i) ((hBit i).mp hh)).ge
      next => exact hHigh _ (hMem i)
    · have hCut := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
      change _ ≤ bareDegree G (e i)
      omega
  change positiveReject a c marks root = false
  have hC : 10 ≤ row c root := hTen ▸ hAfter root
  have hNo := anyBelow_eq_false (n := 13) (f := fun i =>
      decide (row c i < max (if marks.testBit i then 8 else 6) (pop13 (row a i)))) (fun j hj =>
    decide_eq_false (Nat.not_lt.mpr ((hFloor ⟨j,hj⟩).trans (hAfter ⟨j,hj⟩))))
  simp only [positiveReject,decide_eq_false (Nat.not_lt_of_ge hC),Bool.false_or,hNo]

#print axioms positive_caps_after_sound
#print axioms positive_trace_sound
end Erdos151.Order67.RankTwelveSupport
