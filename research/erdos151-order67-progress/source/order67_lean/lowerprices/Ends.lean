import order67_lean.lowerprices.Incidence
import order67_lean.lowerprices.Crossing

/-! Reindex both ends of an edge at their own roots, including diagonal groups. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical
noncomputable section
local notation "Σ₆₇" => Exterior41.total

def atBare (c : Book) (G : Host) (v : V) :=
  Σ₆₇ fun y => keep (Bare G v y) (bareEnd c (key G v) (key G y))
def atMark (c : Book) (G : Host) (v : V) :=
  Σ₆₇ fun y => keep ((marked G).adj v y) (markEnd c (key G v) (key G y))

private theorem kadd (p : Prop) (a b : Int) :
    keep p (a+b) = keep p a + keep p b := by by_cases h : p <;> simp [keep,h]

private theorem ksub (p : Prop) (a b : Int) :
    keep p (a-b) = keep p a - keep p b := by by_cases h : p <;> simp [keep,h]

private theorem kmul (p : Prop) (a b : Int) :
    keep p (a*b) = a * keep p b := by by_cases h : p <;> simp [keep,h]

private theorem branch (p : Prop) (b : Bool) (a : Int) :
    keep p (if b then a else 0) = keep (p ∧ b = true) a := by
  cases b <;> simp [keep]

private theorem endpoints (G : Host) (v : V) (r : Rates) :
    Σ₆₇ (fun y => keep (Bare G v y) (if (key G y).high then r.high else r.low)) =
    r.low * (((key G v).b : Int) - (key G v).t) + r.high * (key G v).t := by
  have eq := total_congr (f := fun y => keep (Bare G v y)
    (if (key G y).high then r.high else r.low))
    (g := fun y => keep (Bare G v y) r.low +
      keep (Bare G v y ∧ 6 ≤ bareDegree G y) (r.high - r.low)) (by
        intro y
        by_cases e : Bare G v y <;> by_cases h : 6 ≤ bareDegree G y <;>
          simp [keep,key_high,e,h] <;> omega)
  rw [eq,total_add,total_keep,total_keep]
  change (((key G v).b : Int) * r.low + ((key G v).t : Int) * (r.high - r.low)) = _
  rw [Int.mul_comm _ r.low,Int.mul_comm _ (r.high - r.low),Int.sub_mul,Int.mul_sub]
  omega

theorem atBare_eq (c : Book) (G : Host) (v : V) :
    let p := key G v
    let r := c.rates p
    atBare c G v = r.low * ((p.b : Int)-p.t) + r.high * p.t +
      (r.raw : Int) * Σ₆₇ (fun y => keep (Bare G v y) (rawB (key G y))) +
      (r.clip : Int) * Σ₆₇ (fun y => keep (Bare G v y) (clipB p (key G y))) +
      (if p.high then (r.back : Int) * (2 * Σ₆₇ (fun y => keep (Bare G v y) (backB (key G y)))) else 0) +
      Σ₆₇ (fun y => keep (Bare G v y) (ps r (privateB p (key G y)))) := by
  simp only [atBare,bareEnd,kadd,total_add,endpoints]
  cases h : (key G v).high <;>
    simp only [Bool.false_eq_true,if_false,if_true,kmul,total_mul]
  simp [keep]

private theorem high_pay (G : Host) (v : V) (z : Int) :
    Σ₆₇ (fun y => keep ((marked G).adj v y) (if (key G y).high then z else 0)) =
      z * Pay.highMarked G v := by
  rw [Int.mul_comm,Pay.highMarked,← total_keep]
  apply total_congr
  intro y
  rw [branch,key_high]
  rfl

private theorem cross_pay (G : Host) (v : V) (z : Int) :
    Σ₆₇ (fun y => keep ((marked G).adj v y)
      (if (key G v).a && !(key G y).a then z else 0)) =
    (if (key G v).a then z * crossingAt G v else 0) := by
  by_cases a : active G v
  · rw [if_pos ((key_active G v).mpr a), Int.mul_comm, crossingAt, ← total_keep]
    apply total_congr
    intro y
    by_cases b : active G y <;> simp [key,keep,a,b]
  · simp [key,keep,a]

theorem atMark_eq (c : Book) (G : Host) (v : V) :
    let p := key G v
    let r := c.rates p
    atMark c G v = r.mark * degree (marked G) v +
      (r.raw : Int) * Σ₆₇ (fun y => keep ((marked G).adj v y) (rawM (key G y))) +
      (r.clip : Int) * Σ₆₇ (fun y => keep ((marked G).adj v y) (clipM (key G y))) -
      (if p.high then (r.back : Int) * Σ₆₇ (fun y => keep ((marked G).adj v y) (backM (key G y))) else 0) -
      (if p.a then ((r.inside : Int) + c.e) * crossingAt G v else 0) +
      ts r (fun i => i) * Pay.highMarked G v := by
  simp only [atMark,markEnd,kadd,ksub,total_add,total_sub,high_pay,cross_pay]
  rw [total_keep,Int.mul_comm _ (c.rates (key G v)).mark]
  cases h : (key G v).high <;>
    simp only [Bool.false_eq_true,if_false,if_true,kmul,total_mul,degree]
  simp [keep]

end
end Erdos151.Order67.LowerPrices
