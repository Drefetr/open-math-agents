import order67_lean.master.BusyPoint36

/-! Low outsiders at a pure twelve. Count the single users at each
high anchor as one plus an indicator for double occupancy. Low anchors
can pay for their single users out of their own bare incidences. -/
namespace Erdos151.Order67.Master.Spend36.Sloped.Busy
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.single_bound Pure.anchor Pure.marked_zero Pure.count_single
  from order67_lean.lowerprices.Pure

noncomputable def supply (G : Host) (y : V) : Int :=
  2*((Reduction.bareDegree G y:Int)-highBare G y) +
    (if Reduction.bareDegree G y < 6 then 2*((Reduction.bareDegree G y:Int)-highBare G y) else 0)

private theorem single_pay {G : Host} {x : V} (cap : Cap G)
    (pure : degree G x = Reduction.bareDegree G x) (hx : Reduction.bareDegree G x = 12) :
    2 * Pay.clipBare G x + 2 * Exterior41.total (fun y => (count (Pure.single G x y) : Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2 * ((highBare G x:Int) + count (double35 G x)) := by
  have hi : high G x := by unfold high; omega
  change _ ≤ _ + 2 * ((count (fun y => Reduction.Bare G x y ∧ high G y) : Int) + _)
  unfold Pay.clipBare
  rw [← indicator,← indicator,← total_mul,← total_mul,← total_add,← total_add,
    ← total_mul,← total_add]
  apply Exterior41.total_le
  intro y
  by_cases a : Reduction.Bare G x y
  · obtain ⟨top,low⟩ := Pure.single_bound cap a
    rw [hx] at top
    rw [show Pay.highBare G y = highBare G y by rfl]
    by_cases b : high G y
    · have nb : ¬ Reduction.bareDegree G y < 6 := Nat.not_lt.mpr b
      simp only [double35,keep,supply,hi,b,a,a.1,nb,not_true_eq_false,and_false,
        true_and,if_pos]
      split <;> omega
    have lt : Reduction.bareDegree G y < 6 := Nat.lt_of_not_ge b
    simp only [double35,keep,supply,hi,b,a,a.1,lt,not_true_eq_false,
      and_false,false_and,if_pos]
    omega
  have e : ¬ G.adj x y := fun t => a (Pure.anchor pure t)
  have z : count (Pure.single G x y) = 0 := count_empty fun _ s => e s.2.2.1
  simp [double35,keep,e,a,z]

theorem low_bill {G : Host} {x : V} (f : Facts G) (p : Exterior G)
    (h : Reduction.highCount G = 36) (hx : Reduction.bareDegree G x = 12) :
    4*(19+(highBare G x:Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2*((highBare G x:Int)+count (double35 G x)+2*noContact G x) := by
  have hi : high G x := by unfold high; omega
  have pure := p.pure x (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hi)
  have width := Pay.lowOut_eq G x
  simp only [Pure.marked_zero pure,keep,hi,not_true_eq_false,if_false,pure,hx,h,
    show Pay.highBare G x = highBare G x by rfl] at width
  have pay := Exterior41.total_le (Pure.count_single G x)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun v y => keep (Pure.single G x y v) 1)] at pay
  simp only [indicator] at pay
  have budget := single_pay f.cap pure hx
  rw [Pay.clipBare_eq] at budget
  rw [show noContact G x = count (Pure.zeros G x) by rfl]
  omega

end Erdos151.Order67.Master.Spend36.Sloped.Busy
