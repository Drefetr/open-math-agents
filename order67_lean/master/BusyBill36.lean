import order67_lean.master.SlopeBill36

/-! At a pure twelve, two single users at a high anchor constrain
each uncovered outsider. A schedule of three prices records these uses. -/
namespace Erdos151.Order67.Master.Spend36.Sloped.Busy

structure Book where
  z0 : Nat
  z1 : Nat
  z2 : Nat
  fee : Nat → Nat
  cap : Nat → Int

def rate (b : Book) (t : Nat) : Int :=
  (if t ≤ 0 then (b.z0 : Int) else 0) +
  (if t ≤ 1 then (b.z1 : Int) else 0) +
  (if t ≤ 2 then (b.z2 : Int) else 0)

def cutoff (k z : Nat) : Nat := 13 - (k+z+if z = 3 then 1 else 0)

def Good (n : Nat) (b : Book) : Prop :=
  (List.range 13).all (fun t => (List.range (t+1)).all fun k =>
    (List.range 4).all fun z => decide (k+z+(if z = 3 then 1 else 0) ≤ 13 →
      (z = 3 → k ≤ n) →
      (b.fee t : Int)*(2*((t:Int)+k+2*z)) ≤ b.cap t + (z:Int)*rate b (cutoff k z))) = true

instance (n : Nat) (b : Book) : Decidable (Good n b) := by unfold Good; infer_instance

def addV (b : Book) (d t : Nat) : Int :=
  if d = 12 then b.cap t - (b.fee t:Int)*(4*(19+(t:Int)))
  else if d < 6 then 36*rate b t else 0

def addE (b : Book) (d t d' t' : Nat) : Int :=
  if d = 12 then (b.fee t:Int)*(2*((d':Int)-t') +
    (if d' < 6 then 2*((d':Int)-t') else 0)) else 0

end Erdos151.Order67.Master.Spend36.Sloped.Busy
