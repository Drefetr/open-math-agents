import order67_lean.lowerprices.Catalog
import order67_lean.lower33.Lower33

/-! Ordered unit columns use recipient first. Each donor uses one completion
of its marked link throughout the supply and every high-recipient tail row. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical
noncomputable section

/-- Completions are spanning relations with isolates off the marked link.
The extremal estimates for a selected completion remain explicit inputs. -/
structure Links (G : Host) (k : V → Nat) where
  F : V → Host
  onLink : ∀ y x z, (F y).adj x z → (marked G).adj y x
  extendsLink : ∀ y x z, G.adj y x → G.adj y z → G.adj x z → (F y).adj x z
  free : ∀ y x z w, ¬ Tri (F y) x z w
  minDegree : ∀ y x, (marked G).adj y x →
    linkDelta (degree (marked G) y) (k y) ≤ degree (F y) x
  maxDegree : ∀ y x, (marked G).adj y x → degree (F y) x ≤ k y
  floor : ∀ y, (linkFloor (degree (marked G) y) (k y) : Int) ≤ edges (F y)

namespace Links
variable {G : Host} {k : V → Nat} (L : Links G k)

def units (x y : V) : Nat :=
  if (marked G).adj y x then degree (marked G) y - 1 - degree (L.F y) x else 0

def u (x y : V) : Int := L.units x y

theorem nonneg (x y : V) : 0 ≤ L.u x y := Int.natCast_nonneg _

theorem off {x y : V} (e : ¬ (marked G).adj x y) : L.u x y = 0 := by
  simp [u,units,show ¬ (marked G).adj y x from fun a => e ((marked G).symm a)]

theorem upper (h4 : K4Free G) (cap : Cap G) (x y : V) : L.u x y ≤ 12 := by
  have := degree_le h4 cap y
  have := degree_split G y
  unfold u units
  split <;> omega

theorem unitMass (h4 : K4Free G) (cap : Cap G) :
    Exterior41.total (fun x => Exterior41.total (L.u x)) ≤ 67*13*12 := by
  have a : Exterior41.total (fun _ => 13*12) = 67*13*12 := by
    simpa [keep,count_all] using total_keep (fun _ => True) (13*12)
  rw [← a]
  apply total_le
  intro x
  have b : Exterior41.total (L.u x) ≤ (degree (marked G) x : Int) * 12 := by
    unfold degree
    rw [← total_keep]
    apply total_le
    intro y
    by_cases m : (marked G).adj x y
    · simpa [keep,m] using L.upper h4 cap x y
    · simp [keep,m,L.off m]
  have := degree_le h4 cap x
  have := degree_split G x
  omega

theorem degree_lt {x y : V} (m : (marked G).adj y x) :
    degree (L.F y) x < degree (marked G) y :=
  count_lt (fun z a => L.onLink y z x ((L.F y).symm a)) m ((L.F y).loopless x)

private theorem cast_total (f : V → Nat) :
    (Reduction.total f : Int) = Exterior41.total (fun v => (f v : Int)) := by
  unfold Reduction.total Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem conservation (y : V) :
    Exterior41.total (fun x => L.u x y) + 2 * edges (L.F y) =
      ((degree (marked G) y * (degree (marked G) y - 1) : Nat) : Int) := by
  rw [← twice_edges,← sum_degree,← total_add,Int.natCast_mul]
  change _ = (count ((marked G).adj y) : Int) * _
  rw [← total_keep]
  apply total_congr
  intro x
  by_cases m : (marked G).adj y x
  · have := L.degree_lt m
    simp only [u,units,keep,m,if_true]
    omega
  · have z : degree (L.F y) x = 0 := count_empty fun z e => m (L.onLink y x z e)
    simp [u,units,m,z,keep]

theorem supply (y : V) :
    Exterior41.total (fun x => L.u x y) ≤
      ((degree (marked G) y * (degree (marked G) y - 1) -
        2*linkFloor (degree (marked G) y) (k y) : Nat) : Int) := by
  have := L.conservation y
  have := L.floor y
  omega

private theorem times (f : V → Nat) (a : Nat) :
    Reduction.total f * a = Reduction.total (fun x => f x * a) := by
  unfold Reduction.total
  induction List.finRange 67 with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul,ih]

private theorem chord {lo hi v i : Nat} (a : lo ≤ i) (b : i ≤ hi) (c : v ≤ hi) :
    (v-i)*(hi-lo) ≤ (v-lo)*(hi-i) := by
  by_cases d : v ≤ i
  · simp [Nat.sub_eq_zero_of_le d]
  have t : (v-i)*(i-lo) ≤ (i-lo)*(hi-i) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [show hi-lo = (hi-i)+(i-lo) by omega, Nat.mul_add]
  rw [show v-lo = (v-i)+(i-lo) by omega, Nat.add_mul]
  exact Nat.add_le_add_left t _

private theorem small (y : V) (i : Nat)
    (a : i ≤ degree (marked G) y - 1 - k y) :
    Reduction.total (fun x => L.units x y - i) ≤
      degree (marked G) y * (degree (marked G) y - 1) -
        2*linkFloor (degree (marked G) y) (k y) - degree (marked G) y * i := by
  have eq : (Reduction.total (fun x => L.units x y - i) : Int) +
      ((degree (marked G) y * i : Nat) : Int) = Exterior41.total (fun x => L.u x y) := by
    rw [cast_total,Int.natCast_mul]
    change _ + (count ((marked G).adj y) : Int) * _ = _
    rw [← total_keep,← total_add]
    apply total_congr
    intro x
    by_cases m : (marked G).adj y x
    · have := L.maxDegree y x m
      simp only [u,units,m,if_true,keep]
      omega
    · simp [keep,u,units,m]
  have := L.supply y
  omega

/-- The middle piece is a chord bound with a strictly positive denominator.
The endpoint pieces cover the empty link and a constant interval. -/
theorem tail_bound (y : V) (i : Nat) :
    Reduction.total (fun x => L.units x y - i) ≤
      tail (degree (marked G) y) (k y) i := by
  let h := degree (marked G) y
  let lo := h - 1 - k y
  let hi := h - 1 - linkDelta h (k y)
  have bound (x : V) : L.units x y ≤ hi := by
    unfold units hi h
    split
    next m => have := L.minDegree y x m; omega
    · omega
  unfold tail
  dsimp only
  split
  next a => exact L.small y i a
  split
  next b =>
    have z : (fun x => L.units x y - i) = (fun _ => 0) := by
      funext x
      exact Nat.sub_eq_zero_of_le (Nat.le_trans (bound x) b)
    apply Int.ofNat_le.mp
    rw [z,cast_total]
    simp
  have pos : 0 < hi-lo := by unfold hi lo h; omega
  apply (Nat.le_div_iff_mul_le pos).mpr
  have s := L.small y lo (Nat.le_refl _)
  rw [Nat.mul_comm (degree (marked G) y) lo] at s
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (hi-i) s)
  rw [times,times]
  exact total_mono fun x => chord (by unfold lo h; omega)
    (by unfold hi h; omega) (bound x)

theorem highTail (y : V) (i : Nat) :
    Exterior41.total (fun x => keep (high G x) (L.u x y)) ≤
      (i : Int) * count (fun x => (marked G).adj y x ∧ high G x) +
        tail (degree (marked G) y) (k y) i := by
  apply Int.le_trans _ (Int.add_le_add_left (Int.ofNat_le.mpr (L.tail_bound y i)) _)
  rw [Int.mul_comm,← total_keep,cast_total,← total_add]
  apply total_le
  intro x
  by_cases m : (marked G).adj y x <;> by_cases hx : high G x <;>
    simp [keep,m,hx,u,units] <;> omega

end Links
end
end Erdos151.Order67.LowerPrices
