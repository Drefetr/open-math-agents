import order67_lean.master.CnfPrice38

/-! Interpret a rate at one root. The three independent estimates
use singleton counts, diameter, and the number of double groups. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Conflict
open Reduction Exterior41 LowerPrices PurePrices Conflict37
open scoped Classical
open private keep_ADD keep_MUL from order67_lean.master.PurePrices
variable {G : Host} {x : V} {lim : Int}

private theorem dom_row (f : Facts G) (p : Exterior G) (a : Initial34.Partition G)
    (done : Complete G) (x : V) (u : Nat) (ok : u = 0 ∨ 6 ≤ Reduction.bareDegree G x) :
    0 ≤ (u:Int) * (((Selection.r G x:Int)*(27-2*(Reduction.bareDegree G x:Int)+Selection.r G x))/2 -
        ((supportSize G:Int)-(Selection.r G x:Int))) + (u:Int)*neighbours (Selection.bareNet G)
      (fun y => keep (high G y) ((Reduction.bareDegree G y:Int)-highBare G y)) x := by
  rcases ok with z|big
  · simp [z]
  have r (y : V) : (Selection.r G y:Int) = (Reduction.bareDegree G y:Int)-highBare G y := by
    rw [r_eq a y]
    have := highBare_le G y
    omega
  have row := diameter f p done x big
  rw [high_pure p a x big] at row
  simp only [r] at row ⊢
  rw [← Int.mul_add]
  exact Int.mul_nonneg (by omega) (by omega)

private theorem busy_row (f : Facts G)
    (p : Exterior G) (double : Busy.CapDoubles G 7) (x : V) (u : Nat)
    (ok : u = 0 ∨ Reduction.bareDegree G x = 12) :
    0 ≤ (u:Int)*(2*((highBare G x:Int)+max ((highBare G x:Int)+4)
        (min 7 (highBare G x:Int)+6))-4*((supportSize G:Int)-12+(highBare G x:Int))) +
      (u:Int)*neighbours (Selection.bareNet G) (Busy.supply G) x := by
  rcases ok with z|d
  · simp [z]
  have price := Busy.low_bill f p d
  have k : count (double35 G x) ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  have z := Pure.zero12 f.free f.cap (v := x) d
  have cap := double x d
  change _ + (u:Int)*Exterior41.total (fun y => keep (Reduction.Bare G x y) (Busy.supply G y)) ≥ _
  rw [← Int.mul_add]
  exact Int.mul_nonneg (by omega) (by omega)

private theorem local_row (f : Facts G) (p : Exterior G)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (x : V) (r : Rate)
    (ok : (if Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12 then
      options (supportSize G) r (Reduction.bareDegree G x) (highBare G x) lim
      else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0)) = true) :
    0 ≤ r.fill - (r.pin:Int)*(2*((supportSize G:Int)-(Selection.r G x:Int))) +
      (r.pin:Int)*neighbours (Selection.bareNet G)
        (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x +
      (r.port:Int)*neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
        (min (14-(Reduction.bareDegree G x:Int)) ((Reduction.bareDegree G y:Int)-highBare G y))) x +
      (r.conflict:Int)*neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
        (hcap (Reduction.bareDegree G y) (degree G y) -
          ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
  split at ok
  case isFalse =>
    obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
    simp [a,b,c,d]
  case isTrue d =>
    have hi : high G x := by unfold high; omega
    have pure := high_pure p a x hi
    obtain ⟨le,units⟩ := partition_units f p a done pr d
    have fee := lookup ok units
    unfold localPrice at fee
    have c := Int.mul_le_mul_of_nonneg_left (Spend38.cnf f p a cap bill d) (Int.natCast_nonneg r.conflict)
    have po := Int.mul_le_mul_of_nonneg_left (port f.cap pure).1 (Int.natCast_nonneg r.port)
    have pi := Spend38.pin p pure hi
    have e : (Selection.r G x:Int) = (Reduction.bareDegree G x:Int)-highBare G x := by
      rw [r_eq a x]
      have := highBare_le G x
      omega
    rw [← e,show (count (singles G x):Int) = ((count (singles G x)-j G x:Nat):Int)+j G x by omega] at pi
    have row := Int.mul_le_mul_of_nonneg_left pi (Int.natCast_nonneg r.pin)
    rw [← Int.add_assoc (2*(noContact G x:Int)) _ (j G x:Int), Int.mul_add] at row
    rw [Int.mul_add] at c
    rw [Int.mul_sub (r.conflict:Int)] at fee
    omega

theorem measure (f : Facts G) (p : Exterior G)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (double : Busy.CapDoubles G 7)
    (x : V) (r : Rate)
    (ok : allowedRate (supportSize G) r (Reduction.bareDegree G x) (highBare G x) lim = true) :
    0 ≤ bonus (supportSize G) r (Reduction.bareDegree G x) (highBare G x) + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (transfer r (Reduction.bareDegree G x)
        (Reduction.bareDegree G y) (highBare G y) (degree G y))) := by
  rw [allowedRate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have localH := local_row f p a done pr cap bill x r ok.1.1
  have dm := dom_row f p a done x r.dom ok.1.2
  have bz := busy_row f p double x r.busy ok.2
  have tr (y : V) : transfer r (Reduction.bareDegree G x) (Reduction.bareDegree G y)
        (highBare G y) (degree G y) =
      (r.pin:Int)*((Reduction.bareDegree G y:Int)-highBare G y) +
      (r.port:Int)*keep (¬ high G y)
        (min (14-(Reduction.bareDegree G x:Int)) ((Reduction.bareDegree G y:Int)-highBare G y)) +
      (r.conflict:Int)*keep (¬ high G y)
        (hcap (Reduction.bareDegree G y) (degree G y) - ((Reduction.bareDegree G y:Int)-highBare G y)) +
      (r.dom:Int)*keep (high G y) ((Reduction.bareDegree G y:Int)-highBare G y) +
      (r.busy:Int)*Busy.supply G y := by
    by_cases low : 6 ≤ Reduction.bareDegree G y
    · simp [transfer,Busy.supply,Spend37.Sloped.Busy.supply,high,keep,low,Nat.not_lt.mpr low]
    simp [transfer,Busy.supply,Spend37.Sloped.Busy.supply,high,keep,low,Nat.lt_of_not_ge low]
  simp only [tr,keep_ADD,keep_MUL,total_add,total_mul]
  simp only [neighbours,Selection.bareNet] at localH dm bz
  rw [bonus,← r_eq a x]
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Conflict
