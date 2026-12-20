import order67_lean.master.TripleBill35
import order67_lean.master.BusyDouble35
import order67_lean.master.BusyNonusers35

/-! Count all single users at a twelve. The exceptional group of
seven doubles loses three anchor slots to the uncovered triangle. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.single_bound Pure.anchor Pure.marked_zero Pure.count_single
  from order67_lean.lowerprices.Pure

variable {G : Host} {x : V}

private theorem ordinary (cap : Cap G) (pure : degree G x = Reduction.bareDegree G x)
    (hx : Reduction.bareDegree G x = 12) :
    Exterior41.total (fun y => (count (Pure.single G x y) : Int)) ≤
      2*(12:Int) - highBare G x + count (double35 G x) := by
  have each (y : V) : (count (Pure.single G x y) : Int) ≤
      2*keep (Reduction.Bare G x y) 1 - keep (Reduction.Bare G x y ∧ high G y) 1 +
      keep (double35 G x y) 1 := by
    by_cases a : Reduction.Bare G x y
    · have top := (Pure.single_bound cap a).1
      rw [hx] at top
      by_cases b : high G y
      · simp only [double35,keep,b,a,true_and,if_true]
        split <;> omega
      simp [double35,keep,a,b]
      omega
    have e : ¬ G.adj x y := fun t => a (Pure.anchor pure t)
    have z : count (Pure.single G x y) = 0 := count_empty fun _ s => e s.2.2.1
    simp [double35,keep,a,z]
  have pay := Exterior41.total_le each
  rw [total_add,total_sub,total_mul,indicator,indicator,indicator] at pay
  rw [show (12 : Int) = (Reduction.bareDegree G x:Int) by omega]
  exact pay

theorem all_bill (f : Facts G) (done : Complete G) (p : Exterior G)
    (h : Reduction.highCount G = 35) (small : count (sparse35 G 1) ≤ 1)
    (hx : Reduction.bareDegree G x = 12) :
    4*(20+(highBare G x:Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (2*((Reduction.bareDegree G y:Int) - highBare G y))) +
      2*allLimit (highBare G x) (count (double35 G x)) (noContact G x) := by
  have hi : high G x := by unfold high; omega
  have pure := p.pure x (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hi)
  have width := Pay.lowOut_eq G x
  simp only [Pure.marked_zero pure,keep,hi,not_true_eq_false,if_false,pure,hx,h,
    show Pay.highBare G x = highBare G x by rfl] at width
  have pay := Exterior41.total_le (Pure.count_single G x)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun v y => keep (Pure.single G x y v) 1)] at pay
  simp only [indicator] at pay
  have budget : Exterior41.total (fun y => (count (Pure.single G x y) : Int)) +
      2*noContact G x ≤ allLimit (highBare G x) (count (double35 G x)) (noContact G x) := by
    unfold allLimit
    split
    · next k =>
        have := all_users35 f done p hx k.1 k.2 small (nonusers35 f done p hx k.1 k.2 small)
        omega
    have := ordinary f.cap pure hx
    omega
  have eq : Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (2*((Reduction.bareDegree G y:Int) - highBare G y))) = 2 * Pay.clipBare G x := by
    unfold Pay.clipBare
    rw [← total_mul]
    apply Exterior41.total_congr
    intro y
    have b : Pay.highBare G y = highBare G y := rfl
    by_cases a : G.adj x y
    · simp [a,keep,b,hi,Pure.anchor pure a]
    simp [a,keep,show ¬ Reduction.Bare G x y from fun e => a e.1]
  rw [eq,Pay.clipBare_eq]
  rw [show noContact G x = count (Pure.zeros G x) by rfl] at budget ⊢
  omega

end Erdos151.Order67.Master.Spend35.Sloped.Busy
