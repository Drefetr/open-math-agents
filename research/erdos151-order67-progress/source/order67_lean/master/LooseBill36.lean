import order67_lean.master.BusySigned36
import order67_lean.master.BusyRows36
import order67_lean.master.LooseRates36

/-! Use the three occupancy inequalities with independent nonnegative
multipliers. The signed link bound limits the total number of double
groups and uncovered vertices at a twelve to twelve. -/
namespace Erdos151.Order67.Master.Spend36.Sloped.Occupancy
open Reduction Exterior41 LowerPrices Loose
open scoped Classical
variable {G : Host} {x : V}

structure Book where
  v : Nat
  w : Nat
  u : Nat
  fee : Nat → Nat
  cap : Nat → Int

def bill (b : Book) (k z : Nat) : Int :=
  b.v * demandV k z + b.w * demandW k z + b.u * demandU k z

def pay (b : Book) (t : Nat) : Int :=
  b.v * supplyV t + b.w * supplyW t + b.u * supplyU t

def Good (n : Nat) (b : Book) : Prop :=
  (List.range 13).all (fun t => (List.range (t+1)).all fun k =>
    (List.range 4).all fun z => decide (k+z ≤ 12 → (z = 3 → k ≤ n) →
      (b.fee t : Int)*(2*((t:Int)+k+2*z)) ≤ b.cap t + bill b k z)) = true

instance (n : Nat) (b : Book) : Decidable (Good n b) := by unfold Good; infer_instance

def addV (b : Book) (d t : Nat) : Int :=
  if d = 12 then b.cap t - (b.fee t:Int)*(4*(19+(t:Int)))
  else if d < 6 then pay b t else 0

def addE (b : Book) (d t d' t' : Nat) : Int :=
  if d = 12 then (b.fee t:Int)*(2*((d':Int)-t') +
    (if d' < 6 then 2*((d':Int)-t') else 0)) else 0

def Claims (G : Host) : Prop :=
  Covers G supplyV demandV ∧ Covers G supplyW demandW ∧ Covers G supplyU demandU

noncomputable def takeAt (G : Host) (b : Book) (x : V) : Int :=
  keep (Reduction.bareDegree G x = 12) (bill b (count (double35 G x)) (noContact G x))

noncomputable def giveAt (G : Host) (b : Book) (x : V) : Int :=
  keep (active G x) (pay b (highBare G x))

theorem paid (c : Claims G) (b : Book) :
    Exterior41.total (takeAt G b) ≤ Exterior41.total (giveAt G b) := by
  have split (P : Prop) (x y z : Int) :
      keep P (b.v*x+b.w*y+b.u*z) = b.v*keep P x+b.w*keep P y+b.u*keep P z := by
    by_cases h : P <;> simp [keep,h]
  unfold takeAt giveAt bill pay
  simp only [split,total_add,total_mul]
  exact Int.add_le_add (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left c.1 (Int.natCast_nonneg b.v))
    (Int.mul_le_mul_of_nonneg_left c.2.1 (Int.natCast_nonneg b.w)))
    (Int.mul_le_mul_of_nonneg_left c.2.2 (Int.natCast_nonneg b.u))

variable {n : Nat}

theorem price_root (f : Facts G) (stop : NoSigning G) (done : Complete G) (p : Exterior G)
    (b : Book) (ok : Good n b) (bound : Busy.CapDoubles G n) (hx : Reduction.bareDegree G x = 12) :
    (b.fee (highBare G x) : Int) *
      (2*((highBare G x:Int)+count (double35 G x)+2*noContact G x)) ≤
      b.cap (highBare G x) + takeAt G b x := by
  let z := noContact G x
  let k := count (double35 G x)
  have hz : z ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : k ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  have ht := highBare_le G x
  have possible : k + z ≤ 12 := by
    by_cases haveV : ∃ v, Pure.zeros G x v
    · obtain ⟨v,hv⟩ := haveV
      have := busy_point_signed36 f done stop p hx hv
      omega
    have ne : z = 0 := count_empty fun v h => haveV ⟨v,h⟩
    omega
  have test := List.all_eq_true.mp ok (highBare G x) (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp test k (List.mem_range.mpr (by omega))
  have price := of_decide_eq_true (List.all_eq_true.mp row z (List.mem_range.mpr (by omega)))
  rw [takeAt,keep,if_pos hx]
  exact price possible (bound x hx)

end Erdos151.Order67.Master.Spend36.Sloped.Occupancy
