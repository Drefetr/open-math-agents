import Order67TriangleFreeAtlasFiniteCheck

namespace Erdos151.Order67.AfterIsolation
open Finset

def cycle10Adj (i j : Fin 10) : Prop :=
  (i.val + 1) % 10 = j.val ∨ (j.val + 1) % 10 = i.val

instance (i j : Fin 10) : Decidable (cycle10Adj i j) := by
  unfold cycle10Adj
  infer_instance

def cycle10Independent (T : Finset (Fin 10)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ cycle10Adj i j

def cycle10Even : Finset (Fin 10) := univ.filter fun i => i.val % 2 = 0
def cycle10Odd : Finset (Fin 10) := univ.filter fun i => i.val % 2 = 1

def cycle10IndependentCheck (T : Finset (Fin 10)) : Bool :=
  (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    decide (i ∈ T → j ∈ T → i ≠ j → ¬ cycle10Adj i j)

def cycle10HalfCheck (T : Finset (Fin 10)) : Bool :=
  !(decide (T.card = 5) && cycle10IndependentCheck T) ||
    atlasSupportCheck T cycle10Even || atlasSupportCheck T cycle10Odd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycle10HalfCheck_all :
    ((atlasListSubsets (List.finRange 10)).all cycle10HalfCheck) = true := by
  decide

theorem cycle_ten_independent_five_is_alternating_compact
    (T : Finset (Fin 10)) (hcard : T.card = 5) (hInd : cycle10Independent T) :
    T = cycle10Even ∨ T = cycle10Odd := by
  have hI : cycle10IndependentCheck T = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    exact decide_eq_true (fun hi hj hn => hInd i hi j hj hn)
  have h := List.all_eq_true.mp cycle10HalfCheck_all T (atlasFinset_mem_listSubsets T)
  simp only [cycle10HalfCheck, hcard, decide_true, hI, Bool.true_and, Bool.not_true,
    Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ((atlasSupportCheck_true_iff T cycle10Even).mp h).eq
  · exact Or.inr ((atlasSupportCheck_true_iff T cycle10Odd).mp h).eq

#print axioms cycle10HalfCheck_all
#print axioms cycle_ten_independent_five_is_alternating_compact
end Erdos151.Order67.AfterIsolation
