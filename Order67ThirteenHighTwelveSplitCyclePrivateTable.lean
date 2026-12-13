import Order67ThirteenHighTwelveSplitCycleSupportClasses

/-! Private low fibres constrain the placement of the grade-eight vertices on the four- and six-cycles. -/
namespace Erdos151.Order67.AfterIsolation
open Finset

def splitClassList : List (Finset (Fin 10)) :=
  [splitCycleClass false false, splitCycleClass false true,
   splitCycleClass true false, splitCycleClass true true]

def splitNinePrivateFloor (E : Finset (Fin 10)) (i : Fin 10) : Nat :=
  if i ∈ E then 0 else if splitClassList.any (fun T => decide (i ∉ T ∧ Disjoint T E)) then 3 else 4

def splitSupportCost (E T : Finset (Fin 10)) : Nat :=
  3 + (∑ i ∈ T, splitNinePrivateFloor E i) + 2*(∑ i ∈ univ \ T, splitNinePrivateFloor E i)

def splitPayable (E T : Finset (Fin 10)) (i : Fin 10) : Prop :=
  i ∉ T ∧ (T ∩ E).card ≤ 1 ∧ (Disjoint T E ∨ splitSupportCost E T ≤ 50)

instance (E T : Finset (Fin 10)) (i : Fin 10) : Decidable (splitPayable E T i) := by
  unfold splitPayable
  infer_instance

def splitGradePlacement (E : Finset (Fin 10)) : Prop :=
  (E.filter (fun i => i.val < 4)).card = 1 ∧ (E.filter (fun i => 4 ≤ i.val)).card ≤ 1

instance (E : Finset (Fin 10)) : Decidable (splitGradePlacement E) := by
  unfold splitGradePlacement
  infer_instance

def splitPrivateCheck (E : Finset (Fin 10)) : Bool :=
  if E.card = 0 ∨ 2 < E.card then true else
    !((List.finRange 10).all fun i => decide (i ∈ E) ||
      splitClassList.any (fun T => decide (splitPayable E T i))) ||
        decide (splitGradePlacement E)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem splitPrivateCheck_all :
    (atlasListSubsets (List.finRange 10)).all splitPrivateCheck = true := by decide +kernel

theorem split_cycle_private_grade_placement (E : Finset (Fin 10)) (hPos : 0 < E.card) (hTwo : E.card ≤ 2)
    (hRows : ∀ i ∉ E, ∃ T ∈ splitClassList, splitPayable E T i) :
    splitGradePlacement E := by
  have hRows' : (List.finRange 10).all (fun i => decide (i ∈ E) ||
      splitClassList.any (fun T => decide (splitPayable E T i))) = true := by
    apply List.all_eq_true.mpr
    intro i _
    by_cases h : i ∈ E
    · simp [h]
    · obtain ⟨T,hT,hOK⟩ := hRows i h
      have hAny : splitClassList.any (fun T => decide (splitPayable E T i)) = true :=
        List.any_eq_true.mpr ⟨T,hT,decide_eq_true hOK⟩
      simp [hAny]
  have check := List.all_eq_true.mp splitPrivateCheck_all E (atlasFinset_mem_listSubsets E)
  simpa [splitPrivateCheck,Nat.ne_of_gt hPos,not_lt_of_ge hTwo,hRows'] using check

#print axioms split_cycle_private_grade_placement
end Erdos151.Order67.AfterIsolation
