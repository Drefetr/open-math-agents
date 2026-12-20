import order67_lean.lowerprices.Auxiliary
import order67_lean.lowerprices.EdgeBounds
import order67_lean.lowerprices.Ends
import order67_lean.lowerprices.UnitBound
import order67_lean.lowerprices.Pure

/-! Dual summation on one real host. No enumerated-placement or feasibility
premise is used. Each root owns one end of each of its ambient edges. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
noncomputable section
local notation "Σ₆₇" => Exterior41.total
variable {G : Host} {k : V → Nat} {c : Book}

def income (L : Links G k) (v : V) : Int := Σ₆₇ (L.u v)
def repair (L : Links G k) := Pay.repairs G (Pay.rawResidual G (income L))
    (Pay.clipResidual G (income L))

structure Inputs {G : Host} {k : V → Nat} (L : Links G k) : Prop where
  retention : ∀ x, Retains G x (k x)
  eleven : ∀ x, 11 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 6
  twelve : ∀ x, 12 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 5
  five : ∀ x, active G x → bareDegree G x = 5 → 3 ≤ highBare G x
  floors : Pay.Floors G (income L)
  fuel : Pay.FuelSplit G (income L)
  pure : PureRows G

private theorem hh (G : Host) (v : V) : (key G v).high = true ↔ high G v := key_high G v

private theorem spend (c : Book) (v : V) {R C : Int} {a : Pay.Use}
    (localRows : Pay.LocalRows G v R C a) :
    let r := c.rates (key G v)
    (c.exchange : Int) * (Pay.sigma G v - Pay.tau G v) +
      (c.flow : Int) * (Pay.incoming G v - 6 * a.pool) ≤
    aux c G v a + (r.raw : Int) * R + (r.clip : Int) * C -
      (r.need : Int) * Pay.need G v -
      (if (key G v).high then (r.back : Int) * Pay.slack G v else 0) := by
  let r := c.rates (key G v)
  have x := Int.mul_le_mul_of_nonneg_left localRows.rawRow (Int.natCast_nonneg r.raw)
  have y := Int.mul_le_mul_of_nonneg_left localRows.clipRow (Int.natCast_nonneg r.clip)
  have z := Int.mul_le_mul_of_nonneg_left localRows.demand (Int.natCast_nonneg r.need)
  have sum : Pay.slack G v = Pay.sigma G v + Pay.tau G v := rfl
  change _ ≤ slackBill c (key G v) * Pay.slack G v + bothBill r * a.both +
    rawBill r * a.raw + poolBill c r * a.pool + receiveBill c r * Pay.incoming G v +
    (r.raw : Int) * R + (r.clip : Int) * C - (r.need : Int) * Pay.need G v - _
  by_cases hv : high G v
  · have zero : Pay.sigma G v = 0 := by have := Pay.slack_high hv; omega
    simp only [r,slackBill,hh,hv,if_true,Pay.slack_high hv,zero,receiveBill,bothBill,rawBill,
      poolBill,Pay.Use.size,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_zero,
      Int.mul_left_comm _ (6 : Int),Int.mul_assoc] at x y z ⊢
    omega
  · have zero : Pay.tau G v = 0 := by have := Pay.slack_low hv; omega
    simp only [r,slackBill,hh,hv,if_false,Pay.slack_low hv,zero,receiveBill,bothBill,rawBill,
      poolBill,Pay.Use.size,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_zero,
      Int.mul_left_comm _ (6 : Int),Int.mul_assoc] at x y z ⊢
    omega

private theorem back_charge (c : Book) (h4 : K4Free G) (cap : Cap G)
    (H : highCount G = c.H) (v : V) :
    let p := key G v
    let r := c.rates p
    (if p.high then (r.back : Int) * baseBack c.H p (degree G v) else 0) +
    (if p.high then (r.back : Int) * Σ₆₇ (fun y => keep ((marked G).adj v y) (backM (key G y))) else 0) ≤
    (if p.high then (r.back : Int) * Pay.slack G v else 0) +
    (if p.high then (r.back : Int) * (2 * Σ₆₇ (fun y => keep (Bare G v y) (backB (key G y)))) else 0) := by
  by_cases h : high G v
  · simp only [hh,h,if_true,← Int.mul_add,← H]
    exact Int.mul_le_mul_of_nonneg_left (Pay.back_bound h4 cap h) (Int.natCast_nonneg _)
  · simp [hh,h]

private theorem inside_charge (c : Book) (h4 : K4Free G) (v : V) :
    let p := key G v
    let r := c.rates p
    (if p.a then ((r.inside : Int)+c.e) * crossingAt G v else 0) ≤
      (if p.a then (r.inside : Int) * ((degree (marked G) v : Int)-8) else 0) +
        c.e * keep (active G v) (crossingAt G v : Int) := by
  by_cases a : active G v
  · simp only [key_active,a,keep,if_true,Int.add_mul]
    exact Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left
      (show (crossingAt G v : Int) ≤ (degree (marked G) v : Int)-8 by have := cross_le h4 a; omega) (Int.natCast_nonneg _)) _
  · simp [key_active,a,keep]

def collected (c : Book) (L : Links G k) (v : V) : Int :=
  vertexBill c (key G v) (degree G v) (k v) + aux c G v (repair L v) +
  atBare c G v + atMark c G v + unitAt c L v

def due (c : Book) (L : Links G k) (v : V) : Int :=
  base c (key G v) (degree G v) (k v) -
    c.e * keep (active G v) (crossingAt G v : Int) +
    (c.exchange : Int) * (Pay.sigma G v - Pay.tau G v) +
    (c.flow : Int) * (Pay.incoming G v - 6 * (repair L v).pool)

set_option maxHeartbeats 1200000 in
theorem root_balance (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (pr : PureRows G) (ok : PrivOK c) (v : V) (hv : key G v ∈ groups)
    (l : Pay.LocalRows G v (Pay.rawResidual G (income L) v)
      (Pay.clipResidual G (income L) v) (repair L v)) :
    due c L v ≤ collected c L v := by
  have a := spend c v l
  have b := back_charge c h4 cap H v
  have i := inside_charge c h4 v
  have t := tail_bound L v (c.rates (key G v))
  have u := Int.mul_le_mul_of_nonneg_left (L.supply v)
    (Int.natCast_nonneg (c.rates (key G v)).unit)
  have s := private_bound pr ok v hv
  rw [Pay.raw_eq, Pay.clip_eq,H] at a
  rw [H] at s
  have h : degree G v - (key G v).b = degree (marked G) v := by
    change degree G v - bareDegree G v = _
    have := degree_split G v
    omega
  unfold collected due
  rw [atBare_eq,atMark_eq]
  simp only [vertexBill,unitAt,h,Pay.demand_eq,Int.mul_add,Int.add_mul,Int.mul_neg,
    income,capacity] at a b i t u s ⊢
  have raw : rawFloor (degree G v) (bareDegree G v) (Pay.highBare G v) =
      rawFloor (degree G v) (key G v).b (key G v).t := rfl
  rw [raw] at a
  omega

def value (c : Book) (G : Host) (k : V → Nat) : Int :=
  Σ₆₇ fun v => points c (key G v) (degree G v) (k v)

def livePrice (c : Book) (G : Host) : Int :=
  c.live * supportSize G + c.e * Lower33.exc (Lower33.J G) + c.debt * debt G

private theorem sum_base (c : Book) (G : Host) (k : V → Nat) :
    Σ₆₇ (fun v => base c (key G v) (degree G v) (k v)) =
      scale * value c G k +
      (c.high * highCount G + c.low * (67 - (highCount G : Int))) +
      (c.live * supportSize G + c.e * full G + c.debt * debt G) := by
  have pop : Σ₆₇ (fun v => if (key G v).high then c.high else c.low) =
      c.high * highCount G + c.low * (67 - (highCount G : Int)) := by
    have eq := total_congr (f := fun v => if (key G v).high then c.high else c.low)
      (g := fun v => keep (6 ≤ bareDegree G v) (c.high-c.low) + keep True c.low)
      (by intro v; by_cases h : 6 ≤ bareDegree G v <;> simp [keep,key_high,h])
    rw [eq,total_add,total_keep,total_keep,count_all,highCount,Int.mul_sub,Int.mul_sub,
      Int.mul_comm c.high,Int.mul_comm c.low,Int.mul_comm c.low]
    change ((highCount G : Int) * c.high - (highCount G : Int) * c.low) + 67 * c.low =
      (highCount G : Int) * c.high + (67 * c.low - (highCount G : Int) * c.low)
    omega
  unfold base
  rw [total_add,total_add,total_mul,pop]
  congr 1
  rw [full,debt_eq,supportSize,← indicator,← total_mul,← total_mul,← total_mul,
    ← total_add,← total_add]
  apply total_congr
  intro v
  have h : degree G v - (key G v).b = degree (marked G) v := by
    change degree G v - bareDegree G v = _
    have := degree_split G v
    omega
  rw [h]
  by_cases a : active G v <;> simp [key,keep,a]

theorem price_bound (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) (b : Checked c) (ok : PrivOK c) :
    scale * value c G k + (c.rhs - c.one) + livePrice c G ≤
      c.f.correction - c.f.cut := by
  have p := profile_of_contacts h4 cap L h.floors h.retention h.eleven h.twelve h.five
  have a := Pay.funded h4 cap L.cover h.floors h.fuel
  have lower : Σ₆₇ (due c L) ≤ Σ₆₇ (collected c L) :=
    total_le fun v => root_balance h4 cap H L h.pure ok v (listed h4 cap p v).1 (a.localRows v)
  have high : Σ₆₇ (collected c L) ≤ c.f.correction - c.f.cut := by
    unfold collected
    rw [total_add,total_add,total_add]
    have z := aux_bound h4 cap p b a
    have x := bare_bound h4 cap p b
    have y := mark_bound h4 cap p b
    have u := unit_bound h4 cap p b L
    unfold atBare atMark repair income Defects.correction
    omega
  apply Int.le_trans _ (Int.le_trans lower high)
  unfold due
  rw [total_add,total_add,total_sub,sum_base,total_mul,total_mul,total_mul,total_sub,
      a.exchange,Int.sub_self,Int.mul_zero,total_sub,total_mul,H,crossing_identity h4,
      Int.mul_add]
  have z : 0 ≤ (c.flow : Int) * (Σ₆₇ (Pay.incoming G) -
      6 * Σ₆₇ (fun v => (repair L v).pool)) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.sub_nonneg_of_le a.flow)
  unfold livePrice Book.rhs crossing
  omega

end
end Erdos151.Order67.LowerPrices
