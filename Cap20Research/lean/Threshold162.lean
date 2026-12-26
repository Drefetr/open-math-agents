import Rows162

/-! The rounded capacities depend on a threshold modulo three and
    an integer shift. Six checked columns suffice for all 33 cuts. -/
namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck Word

def rawC (j : ℤ) (y : Row) : ℤ :=
  (j-1+2*(12-(y.1.h:ℤ)))/3

def rawT (j : ℤ) (y : Row) : ℤ :=
  (3*y.1.excess+2*(y.1.b:ℤ)-24-j+3)/3

def capacityC (x : Column true (fun y => y.1.excess))
    (u : (j : ℤ) → Column true (rawC j)) (r : ℤ) : Column true (lateC r) :=
  let a := (u (r%3)).add (V.const _ (r/3))
  ((V.const _ 0).maxV (x.neg.maxV a.neg).neg).cast (by
    intro i
    simp only [lateC,rawC]
    omega)

def capacityT (x : Column true (fun y => y.1.excess))
    (u : (j : ℤ) → Column true (rawT j)) (r : ℤ) : Column true (lateT r) :=
  let a := (u (r%3)).sub (V.const _ (r/3))
  let zero := V.const (size true) 0
  (x.sub ((zero.maxV a).neg.maxV (zero.maxV x).neg).neg).cast (by
    intro i
    simp only [lateT,rawT]
    omega)

end Erdos151.Cap20.Replay
