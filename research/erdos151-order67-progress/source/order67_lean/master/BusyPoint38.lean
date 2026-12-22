import order67_lean.master.BusyCheck37
import order67_lean.master.Spend38
import order67_lean.master.BusyPoint35
import order67_lean.master.SlopeBill38
import order67_lean.master.SlopeUse38

/-! Low outsiders at a pure twelve. Count the single users at each
high anchor as one plus an indicator for double occupancy. Low anchors
can pay for their single users out of their own bare incidences. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Busy
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.marked_zero Pure.count_single
  from order67_lean.lowerprices.Pure

open private Spend37.Sloped.Busy.single_pay from order67_lean.master.BusyCheck37
noncomputable abbrev supply := Spend37.Sloped.Busy.supply
abbrev CapDoubles := Spend37.Sloped.Busy.CapDoubles

theorem low_bill {G : Host} {x : V} (f : Facts G) (p : Exterior G)
    (hx : Reduction.bareDegree G x = 12) :
    4*((supportSize G:Int)-12+(highBare G x:Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2*((highBare G x:Int)+count (double35 G x)+2*noContact G x) := by
  have hi : high G x := by unfold high; omega
  have pure := p.pure x (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hi)
  have := p.size
  have width := Pay.lowOut_eq G x
  simp only [Pure.marked_zero pure,keep,hi,not_true_eq_false,if_false,pure,hx,
    show Pay.highBare G x = highBare G x by rfl] at width
  have pay := Exterior41.total_le (Pure.count_single G x)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun v y => keep (Pure.single G x y v) 1)] at pay
  simp only [indicator] at pay
  have budget := Spend37.Sloped.Busy.single_pay f.cap pure hx
  rw [Pay.clipBare_eq] at budget
  rw [show noContact G x = count (Pure.zeros G x) by rfl]
  unfold supply
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Busy
