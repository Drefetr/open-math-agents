import order67_lean.master.LooseBill36

/-! Compare total payments with the cost of all ordered bare pairs. -/
namespace Erdos151.Order67.Master.Spend36.Sloped.Occupancy
open Reduction Exterior41 LowerPrices
open scoped Classical
open Busy (low_bill supply CapDoubles)
variable {G : Host} {n : Nat}

private theorem measured (f : Facts G) (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 36)
    (p : Exterior G) (b : Book) (ok : Good n b) (bound : CapDoubles G n) (x : V) :
    giveAt G b x - takeAt G b x ≤
      addV b (Reduction.bareDegree G x) (highBare G x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) := by
  by_cases hx : Reduction.bareDegree G x = 12
  · have mass := Int.mul_le_mul_of_nonneg_left (low_bill f p h hx)
      (Int.natCast_nonneg (b.fee (highBare G x)))
    rw [Int.mul_add (↑(b.fee (highBare G x)) : Int) (Exterior41.total _)] at mass
    have price := price_root f stop done p b ok bound hx
    have eq : Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) =
        (b.fee (highBare G x) : Int)*Exterior41.total
          (fun y => keep (Reduction.Bare G x y) (supply G y)) := by
      rw [← total_mul]
      apply Exterior41.total_congr
      intro y
      by_cases e : Reduction.Bare G x y <;> simp [addE,hx,keep,e,supply]
    rw [eq]
    have off : ¬ active G x := fun a => by
      have := WitnessCore.active_low f.free f.cap a
      omega
    rw [giveAt,keep,if_neg off,addV,if_pos hx]
    omega
  have none : takeAt G b x = 0 := by simp [takeAt,keep,hx]
  rw [none]
  by_cases low : Reduction.bareDegree G x < 6
  · have on : active G x := by
      by_contra off
      have := degree_ge f.free f.cap done x
      rw [p.pure x off] at this
      omega
    simp [giveAt,keep,addV,addE,hx,low,on]
  have off : ¬ active G x := fun a => low (Nat.lt_succ_of_le (WitnessCore.active_low f.free f.cap a))
  simp [giveAt,keep,addV,addE,hx,low,off]

theorem busy_rows (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (p : Exterior G) (c : Claims G)
    (b : Book) (ok : Good n b) (bound : CapDoubles G n) :
    0 ≤ Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) +
      Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y)))) := by
  have total := Exterior41.total_le (measured f stop done h p b ok bound)
  rw [total_sub,total_add] at total
  exact Int.le_trans (Int.sub_nonneg_of_le (paid c b)) total

end Erdos151.Order67.Master.Spend36.Sloped.Occupancy
