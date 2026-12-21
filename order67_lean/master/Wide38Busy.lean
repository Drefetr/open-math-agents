import order67_lean.master.Wide38Bill
import order67_lean.master.Wide38Geometry
import order67_lean.master.BusyRows36

/-! At any twelve-root the double groups, zero vertices and contacts
use disjoint slots. The count survives even with mixed high vertices. -/
namespace Erdos151.Order67.Master.Wide38
open Spend36.Sloped.Busy (CapDoubles supply)
open Wide36 (mark)
open private Spend36.Sloped.Busy.single_pay from order67_lean.master.BusyContacts36
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.marked_zero Pure.count_single Pure.single from order67_lean.lowerprices.Pure
open Wide37 (busy bonus)

theorem low_bill {G : Host} {x : V} (f : Facts G) (stop : NoSigning G)
    (h : Reduction.highCount G = 38) (hx : Reduction.bareDegree G x = 12) :
    4*(17+(highBare G x:Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2*((highBare G x:Int)+count (double35 G x)+2*noContact G x) := by
  have hi : high G x := by unfold high; omega
  have pure : degree G x = Reduction.bareDegree G x := by
    apply Classical.byContradiction
    intro ne
    have := mark f.free stop x ne
    have := degree_le f.free f.cap x
    have := degree_split G x
    omega
  have width := Pay.lowOut_eq G x
  simp only [Pure.marked_zero pure,keep,hi,not_true_eq_false,if_false,pure,hx,h,
    show Pay.highBare G x = highBare G x by rfl] at width
  have pay := Exterior41.total_le (Pure.count_single G x)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun v y => keep (Pure.single G x y v) 1)] at pay
  simp only [indicator] at pay
  have budget := Spend36.Sloped.Busy.single_pay f.cap pure hx
  rw [Pay.clipBare_eq] at budget
  rw [show noContact G x = count (Pure.zeros G x) by rfl]
  omega

open private keep_MUL from order67_lean.master.PurePrices
open Five36 (At Row)
variable {G : Host} {cap : Nat}
theorem contacts (f : Facts G) (stop : NoSigning G) (h : Reduction.highCount G = 38)
    (bound : CapDoubles G cap) (b : Nat → Int → Nat)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V) :
    0 ≤ busy b (s x) * allowance cap (s x).t + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (busy b (s x) * bonus (s y))) := by
  simp only [keep_MUL,total_mul,←Int.mul_add]
  have yEq (y) : bonus (s y) = supply G y := by
    simp only [Wide37.bonus,supply,(a y).bare,(a y).high]
  simp only [busy,(a x).bare,(a x).high,yEq]
  split
  · next hx =>
    apply Int.mul_nonneg (Int.natCast_nonneg _)
    have bill := low_bill f stop h hx
    have hz : noContact G x ≤ 3 := Pure.zero12 f.free f.cap hx
    have hk : count (double35 G x) ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
    have := bound x hx
    unfold allowance
    omega
  simp
end Erdos151.Order67.Master.Wide38
