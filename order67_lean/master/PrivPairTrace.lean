import order67_lean.master.PrivPairInput0
import order67_lean.master.PrivPairInput1
import order67_lean.master.PrivPairInput2
import order67_lean.master.PrivPairInput3
import order67_lean.master.PrivPairInput4
import order67_lean.master.PrivPairStep0
import order67_lean.master.PrivPairStep1
import order67_lean.master.PrivPairStep2
import order67_lean.master.PrivPairStep3
import order67_lean.master.PrivPairStep4
import order67_lean.master.PrivPairStep5
import order67_lean.master.PrivPairStep6
import order67_lean.master.PrivPairStep7
import order67_lean.master.PrivPairStep8
import order67_lean.master.PrivPairStep9
import order67_lean.master.PrivPairStep10

/-! All input clauses follow from the model. Forward chaining yields
the empty clause, ruling out the model. -/
namespace Erdos151.Order67.Master.Priv.Pair
open Data

theorem impossible {p : Nat → Bool} (d : Model p) : False := by
  have proper : Good (fun i => p i = true) := by
    intro i hi
    change p i = true at hi
    simp [d.neg,hi]
  have h0 := Input0.valid d (fun i h => (Nat.not_lt_zero _ h).elim)
  have h1 := Input1.valid d h0
  have h2 := Input2.valid d h1
  have h3 := Input3.valid d h2
  have h4 := Input4.valid d h3
  have t0 := Step0.valid proper h4
  have t1 := Step1.valid proper t0
  have t2 := Step2.valid proper t1
  have t3 := Step3.valid proper t2
  have t4 := Step4.valid proper t3
  have t5 := Step5.valid proper t4
  have t6 := Step6.valid proper t5
  have t7 := Step7.valid proper t6
  have t8 := Step8.valid proper t7
  have t9 := Step9.valid proper t8
  have t10 := Step10.valid proper t9
  have h := t10 30748 (by decide)
  have empty : fact 30748 = 0 := by decide +kernel
  obtain ⟨_,hit,_⟩ := h
  simp [empty] at hit

end Erdos151.Order67.Master.Priv.Pair
