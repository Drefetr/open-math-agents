import Order67ThirteenHighTwelveCycleTenHalfCompact
import Order67ThirteenHighTwelveThreeMarkCyclePatterns

/-! The size-five independent sets of the disjoint four- and six-cycles are the four parity classes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset
open ThreeMarkCycles (step)

def splitCycleC4Side (even : Bool) : Finset (Fin 10) :=
  univ.filter fun i => i.val < 4 ∧ (i.val % 2 == 0) = even

def splitCycleC6Side (even : Bool) : Finset (Fin 10) :=
  univ.filter fun i => 4 ≤ i.val ∧ i.val < 10 ∧ ((i.val - 4) % 2 == 0) = even

def splitCycleClass (even4 even6 : Bool) : Finset (Fin 10) :=
  splitCycleC4Side even4 ∪ splitCycleC6Side even6

def splitCycleAdjacent (i j : Fin 10) : Prop :=
  step true i = j ∨ step true j = i

instance (i j : Fin 10) : Decidable (splitCycleAdjacent i j) := by
  unfold splitCycleAdjacent
  infer_instance

def splitCycleIndependent (T : Finset (Fin 10)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ splitCycleAdjacent i j

def splitCycleIndependentCheck (T : Finset (Fin 10)) : Bool :=
  (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    decide (i ∈ T → j ∈ T → i ≠ j → ¬ splitCycleAdjacent i j)

def splitCycleClassCheck (T : Finset (Fin 10)) : Bool :=
  !(decide (T.card = 5) && splitCycleIndependentCheck T) ||
    decide (T = splitCycleClass false false ∨ T = splitCycleClass false true ∨
      T = splitCycleClass true false ∨ T = splitCycleClass true true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem splitCycleClassCheck_all :
    (atlasListSubsets (List.finRange 10)).all splitCycleClassCheck = true := by
  decide +kernel

theorem split_cycle_independent_five_is_parity_class (T : Finset (Fin 10))
    (hCard : T.card = 5) (hInd : splitCycleIndependent T) :
    T = splitCycleClass false false ∨ T = splitCycleClass false true ∨
      T = splitCycleClass true false ∨ T = splitCycleClass true true := by
  have hCheck : splitCycleIndependentCheck T = true := by
    unfold splitCycleIndependentCheck
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    exact decide_eq_true (fun hiT hjT hne hadj => hInd i hiT j hjT hne hadj)
  have hall := List.all_eq_true.mp splitCycleClassCheck_all T (atlasFinset_mem_listSubsets T)
  have hClasses : decide (T = splitCycleClass false false ∨ T = splitCycleClass false true ∨
      T = splitCycleClass true false ∨ T = splitCycleClass true true) = true := by
    simpa [splitCycleClassCheck,hCard,hCheck] using hall
  exact of_decide_eq_true hClasses

theorem split_cycle_parity_class_sizes :
    (splitCycleC4Side false).card = 2 ∧ (splitCycleC4Side true).card = 2 ∧
    (splitCycleC6Side false).card = 3 ∧ (splitCycleC6Side true).card = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split_cycle_grade8_mask_bound :
    ∀ grade : Fin 10 → Bool, (∃ i, grade i = false) →
      (∀ i, grade i = false → ∃ even4 even6,
        i ∉ splitCycleClass even4 even6 ∧
          ((splitCycleClass even4 even6).filter fun j => grade j = true).card ≤ 1) →
      (univ.filter fun i => grade i = true).card ≤ 2 := by
  decide +kernel

#print axioms splitCycleClassCheck_all
#print axioms split_cycle_independent_five_is_parity_class
#print axioms split_cycle_parity_class_sizes
#print axioms split_cycle_grade8_mask_bound
end Erdos151.Order67.AfterIsolation
