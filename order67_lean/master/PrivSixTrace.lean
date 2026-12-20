import order67_lean.master.PrivSixInput0
import order67_lean.master.PrivSixInput1
import order67_lean.master.PrivSixInput2
import order67_lean.master.PrivSixInput3
import order67_lean.master.PrivSixStep0
import order67_lean.master.PrivSixStep1
import order67_lean.master.PrivSixStep2
import order67_lean.master.PrivSixStep3
import order67_lean.master.PrivSixStep4
import order67_lean.master.PrivSixStep5
import order67_lean.master.PrivSixStep6
import order67_lean.master.PrivSixStep7
import order67_lean.master.PrivSixStep8
import order67_lean.master.PrivSixStep9

/-! All input clauses follow from the model. Forward chaining yields
the empty clause, ruling out the model. -/
namespace Erdos151.Order67.Master.Priv.Six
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
  have t0 := Step0.valid proper h3
  have t1 := Step1.valid proper t0
  have t2 := Step2.valid proper t1
  have t3 := Step3.valid proper t2
  have t4 := Step4.valid proper t3
  have t5 := Step5.valid proper t4
  have t6 := Step6.valid proper t5
  have t7 := Step7.valid proper t6
  have t8 := Step8.valid proper t7
  have t9 := Step9.valid proper t8
  have h := t9 26869 (by decide)
  have empty : fact 26869 = 0 := by decide +kernel
  obtain ⟨_,hit,_⟩ := h
  simp [empty] at hit

end Erdos151.Order67.Master.Priv.Six
