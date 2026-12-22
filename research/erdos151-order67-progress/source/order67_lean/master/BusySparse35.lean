import order67_lean.master.BusyCheck35

/-! Restrict the charge table to double counts possible when
there is no triangle of active vertices with sparse high contacts. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy

def SparseGood (n : Nat) (b : Book) : Prop :=
  (List.range 13).all (fun t => (List.range (t+1)).all fun k =>
    (List.range 4).all fun z => decide (k+z+(if z = 3 then 1 else 0) ≤ 13 →
      (z = 3 → n+k ≤ 8) →
      (b.fee t : Int)*(2*((t:Int)+k+2*z)) ≤ b.cap t + (z:Int)*rate b (cutoff k z))) = true

instance (n : Nat) (b : Book) : Decidable (SparseGood n b) := by unfold SparseGood; infer_instance

def SparseAccepts (n : Nat) (w : Int) : Prop :=
  ∃ b P cells q g, SparseGood n b ∧ valid b P cells q g 22 w = true

end Erdos151.Order67.Master.Spend35.Sloped.Busy
