import order67_lean.master.HighAcross
import order67_lean.master.MiddleRows

/-! The two price functions use the same active and high sets as the
contact rows. The cut cost is charged once for the whole graph. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33

structure AcrossRates where
  hi : Nat
  ai2 : Nat
  xr : Int
  xt : Int
  xs : Int
  xa : Int
  lim : Nat
  top : Nat

def acrossCost (z : AcrossRates) (H : Nat) (t e : Int) : Int :=
  4 * (z.ai2 : Int) * t * (67 - (H : Int) - t) + z.xa * e

def acrossFloor (m d u : Nat) : Int :=
  if m ≤ 30 ∧ u = 2 then minimum12 d 0 else rootFloor m d u

def acrossRoot (H top : Nat) (p : Key) (d k r a : Nat) : Int :=
  let m := d - p.b
  let j := m - a
  ((H : Int) - 2 * p.t) * ((d : Int) + p.b) + 2 * (13 - (d : Int)) * j +
    if p.high then linkMax m k - acrossFloor top d (r+a) - 38 * m
    else 2 * (6 - (p.b : Int)) * j

def acrossBill (c : Book) (z : AcrossRates) (p : Key) (d k r a : Nat) : Int :=
  (z.hi : Int) * acrossRoot c.H z.top p d k r a +
    (z.ai2 : Int) * Across.term z.lim d (p.b-p.t-r) r a (d-p.b-a) p.a +
    z.xr * ((r : Int) - (if p.a then (p.b : Int) else 0)) +
    z.xt * ((if p.high then (r : Int) else 0) - (if p.a then (p.t : Int) else 0)) +
    z.xs * ((a : Int) - (if p.a then ((d-p.b : Nat) : Int) else 0)) +
    z.xa * (if p.a then ((a : Int) - 8) else 0)

end Erdos151.Order67.Master
