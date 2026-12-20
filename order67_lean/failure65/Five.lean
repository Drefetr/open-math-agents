import order67_lean.exterior41.Exterior41

/-! A proper five-colouring with the prescribed edges on a five-cycle
pulls back to a successful blue prescription. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

def cycleBlue (i j : Fin 5) : Bool :=
  decide ((i.val+1)%5 = j.val ∨ (j.val+1)%5 = i.val)

theorem cycle_good : ∀ i j k : Fin 5, i ≠ j → j ≠ k → k ≠ i →
    ¬ (cycleBlue i j = cycleBlue j k ∧ cycleBlue j k = cycleBlue k i) := by
  decide

theorem five_blue {K : Host} {X : Set67} (f : V → Fin 5)
    (proper : ∀ i j, K.adj i j → f i ≠ f j)
    (blue : ∀ i j, X i → X j → K.adj i j → cycleBlue (f i) (f j) = true) :
    Blue K X := by
  refine ⟨fun i j => cycleBlue (f i) (f j),⟨?_,?_⟩,blue⟩
  · intro i j
    simp [cycleBlue,or_comm]
  · intro x y z xy yz zx
    exact cycle_good _ _ _ (proper x y xy) (proper y z yz) (proper z x zx)

/-- Two outside vertices seeing the same edge cannot be adjacent. -/
theorem label_independent {K : Host} (h4 : K4Free K) {i j u v : V}
    (ij : K.adj i j) (ui : K.adj u i) (uj : K.adj u j)
    (vi : K.adj v i) (vj : K.adj v j) : ¬ K.adj u v :=
  fun uv => h4 u v i j uv ui uj ⟨vi,ij,K.symm vj⟩

end Erdos151.Order67.Failure
