import order67_lean.master.H37Double
import order67_lean.master.H38Rates

namespace Erdos151.Order67.Master.H38
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open Spend36.Sloped.Busy (supply)
open private Spend36.Sloped.Busy.single_pay from order67_lean.master.BusyContacts36
open private Pure.single Pure.marked_zero Pure.count_single from order67_lean.lowerprices.Pure
theorem low_bill {G : Host} {x : V} (f : Facts G) (pure : degree G x = Reduction.bareDegree G x)
    (h : Reduction.highCount G = 38) (hx : Reduction.bareDegree G x = 12) :
    4*(17+(highBare G x:Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2*((highBare G x:Int)+count (double35 G x)+2*noContact G x) := by
  have hi : high G x := by unfold high; omega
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


theorem estimate {G : Host} {x : V} (f : Facts G) (stop : NoSigning G)
    (few : crossing G ≤ 7) (h : Reduction.highCount G = 38) (hx : Reduction.bareDegree G x = 12) :
    debit (highBare G x) ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (credit (Reduction.bareDegree G y) (highBare G y))) := by
  have active8 (v : V) (big : 8 ≤ degree (marked G) v) : active G v := by
    apply Classical.byContradiction
    intro no
    have le : Exterior41.total (fun u => keep (u = v) (degree (marked G) v : Int)) ≤
        Exterior41.total (fun u => keep (¬ active G u) (degree (marked G) u : Int)) := by
      apply Exterior41.total_le
      intro u
      by_cases e : u = v
      · subst u
        simp [keep,no]
      simp only [keep,if_neg e]
      split <;> omega
    rw [total_keep,count_singleton,marked_exterior f.free stop few] at le
    omega
  have sm : count (Initial34.mixed G) ≤ 2 := by
    have le : count (Initial34.mixed G) ≤ count (exposed G) :=
      count_mono fun v hv => ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv.1,hv.2⟩
    have := (exterior_mass f.free stop few).1
    omega
  have pure : degree G x = Reduction.bareDegree G x := by
    have := degree_split G x
    have := degree_le f.free f.cap x
    have := heavy_pure f.free stop (show degree (marked G) x ≤ 4 by omega)
    omega
  have pay := low_bill f pure h hx
  have bound := H37.capSeven f stop active8 sm x hx
  have hz : noContact G x ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : count (double35 G x) ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  change _ ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y))
  unfold debit
  omega

end Erdos151.Order67.Master.H38
