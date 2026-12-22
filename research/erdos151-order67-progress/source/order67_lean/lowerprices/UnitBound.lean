import order67_lean.lowerprices.Columns
import order67_lean.lowerprices.Domain
import order67_lean.lowerprices.Payments
import order67_lean.lowerprices.Units

/-! Apply the two ordered unit prices to actual marked incidences. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
noncomputable section

variable {G : Host} {k : V → Nat}

def unitAt (c : Book) (L : Links G k) (v : V) : Int :=
  let r := c.rates (key G v)
  ((r.raw : Int) + r.clip) * Exterior41.total (L.u v) -
    (r.unit : Int) * Exterior41.total (fun x => L.u x v) -
    ts r (fun _ => 1) * Exterior41.total (fun x => keep (high G x) (L.u x v))

theorem tail_bound (L : Links G k) (v : V) (r : Rates) :
    ts r (fun _ => 1) * Exterior41.total (fun x => keep (high G x) (L.u x v)) ≤
      ts r (fun i => i) * Pay.highMarked G v +
        ts r (fun i => tail (degree (marked G) v) (k v) i) := by
  unfold ts
  induction r.tails with
  | nil => simp
  | cons p ps ih =>
    have b := Int.mul_le_mul_of_nonneg_left (L.highTail v p.1) (Int.natCast_nonneg p.2)
    rw [Int.mul_add,← Int.mul_assoc] at b
    unfold Pay.highMarked at *
    simp only [List.map_cons,List.sum_cons,Int.add_mul,Int.mul_one] at ih ⊢
    omega

theorem unit_sum (L : Links G k) (c : Book) :
    Exterior41.total (unitAt c L) = Exterior41.total (fun x => Exterior41.total
      (fun y => unitBill c (key G x) (key G y) * L.u x y)) := by
  let r (v : V) := c.rates (key G v)
  let expense (v : V) := ((r v).unit : Int)
  let charge (v : V) := ts (r v) (fun _ => 1)
  unfold unitAt
  dsimp only
  rw [total_sub,total_sub]
  have rev (w : V → Int) (f : V → V → Int) :
      Exterior41.total (fun y => w y * Exterior41.total (fun x => f x y)) =
      Exterior41.total (fun x => Exterior41.total (fun y => w y * f x y)) := by
    simp only [← total_mul]
    rw [transpose]
  rw [rev expense L.u,rev charge (fun x y => keep (high G x) (L.u x y)),← total_sub,← total_sub]
  apply total_congr
  intro x
  rw [← total_mul,← total_sub,← total_sub]
  apply total_congr
  intro y
  have h : (key G x).high = true ↔ high G x := key_high G x
  simp only [unitBill,Int.sub_mul,Int.add_mul,h,r,expense,charge]
  by_cases a : high G x
  · simp [h.mpr a,a,keep] <;> omega
  · simp [show ¬ (key G x).high = true from fun t => a (h.mp t),a,keep] <;> omega

theorem unit_bound {c : Book} (h4 : K4Free G) (cap : Cap G)
    (p : LocalProfile G k) (b : Checked c) (L : Links G k) :
    Exterior41.total (unitAt c L) ≤ 10452 * (c.f.unit : Int) := by
  rw [unit_sum,Int.mul_comm]
  refine Int.le_trans ?_ (Int.mul_le_mul_of_nonneg_left (L.unitMass h4 cap)
    (Int.natCast_nonneg c.f.unit))
  rw [← total_mul]
  apply total_le
  intro x
  rw [← total_mul]
  apply total_le
  intro y
  by_cases e : (marked G).adj x y
  · have q := b.pair _ (listed h4 cap p x).1 _ (listed h4 cap p y).1
    simp only [pairTest,Bool.and_eq_true,marked_mixed e,marked_mixed ((marked G).symm e),
      Bool.false_or,decide_eq_true_eq] at q
    exact Int.mul_le_mul_of_nonneg_right q.2.2.1 (L.nonneg x y)
  · simp [L.off e]

end
end Erdos151.Order67.LowerPrices
