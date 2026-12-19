import order67_lean.exterior41.Selection

/-! Fixed ambient sums, with zero contributions from isolates. All linear
combinations are signed. Neither parity nor a division convention is needed. -/

namespace Erdos151.Order67.Exterior41
open Reduction
open scoped Classical

noncomputable def total (f : V → Int) : Int := ((List.finRange 67).map f).sum
noncomputable def keep (P : Prop) (a : Int) : Int := if P then a else 0

theorem total_congr {f g : V → Int} (eq : ∀ x, f x = g x) : total f = total g :=
  congrArg total (funext eq)

theorem total_le {f g : V → Int} (le : ∀ x, f x ≤ g x) : total f ≤ total g := by
  unfold total
  induction List.finRange 67 with
  | nil => exact Int.le_refl _
  | cons v vs ih => exact Int.add_le_add (le v) ih

@[simp] theorem total_zero : total (fun _ => 0) = 0 := by
  unfold total
  induction List.finRange 67 with
  | nil => rfl
  | cons v vs ih => simp [ih]

theorem total_add (f g : V → Int) :
    total (fun v => f v + g v) = total f + total g := by
  unfold total
  induction List.finRange 67 with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem total_sub (f g : V → Int) :
    total (fun v => f v - g v) = total f - total g := by
  unfold total
  induction List.finRange 67 with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem total_mul (k : Int) (f : V → Int) :
    total (fun v => k * f v) = k * total f := by
  unfold total
  induction List.finRange 67 with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem transpose (f : V → V → Int) :
    total (fun x => total (f x)) = total (fun y => total (fun x => f x y)) := by
  suffices ∀ l : List V, (l.map fun x => total (f x)).sum =
      total (fun y => (l.map fun x => f x y).sum) from this _
  intro l
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,total_add]

theorem total_keep (S : Set67) (a : Int) :
    total (fun v => keep (S v) a) = (count S : Int) * a := by
  simp only [count, ← List.countP_eq_length_filter,total]
  induction List.finRange 67 with
  | nil => simp
  | cons x xs ih =>
    by_cases h : S x <;> simp [h,keep,Int.add_mul,Int.add_comm] at ih ⊢ <;> omega

theorem indicator (S : Set67) : total (fun v => keep (S v) 1) = (count S : Int) := by
  rw [total_keep,Int.mul_one]

theorem take_out (P : Prop) (f : V → Int) :
    keep P (total f) = total (fun x => keep P (f x)) := by
  by_cases h : P <;> simp [keep,h]

noncomputable def neighbours (Q : Host) (f : V → Int) (x : V) :=
  total fun y => keep (Q.adj x y) (f y)

theorem neighbours_le {Q : Host} {x : V} {f g : V → Int}
    (h : ∀ y, Q.adj x y → f y ≤ g y) : neighbours Q f x ≤ neighbours Q g x := by
  apply total_le
  intro y
  by_cases e : Q.adj x y <;> simp [keep,e]
  exact h y e

theorem neighbours_add (Q : Host) (x : V) (f g : V → Int) :
    neighbours Q (fun y => f y + g y) x = neighbours Q f x + neighbours Q g x := by
  unfold neighbours
  rw [← total_add]
  exact total_congr fun y => by by_cases e : Q.adj x y <;> simp [keep,e]

theorem neighbours_mul (Q : Host) (x : V) (k : Int) (f : V → Int) :
    neighbours Q (fun y => k * f y) x = k * neighbours Q f x := by
  unfold neighbours
  rw [← total_mul]
  exact total_congr fun y => by by_cases e : Q.adj x y <;> simp [keep,e]

theorem neighbours_const (Q : Host) (x : V) (a : Int) :
    neighbours Q (fun _ => a) x = (degree Q x : Int) * a := total_keep _ _

theorem balance (Q : Host) (f : V → Int) :
    total (neighbours Q f) = total (fun v => (degree Q v : Int) * f v) := by
  unfold neighbours
  rw [transpose (fun x y => keep (Q.adj x y) (f y))]
  apply total_congr
  intro y
  rw [← neighbours_const]
  exact total_congr fun x => by rw [show Q.adj x y = Q.adj y x from
    propext ⟨fun h => Q.symm h,fun h => Q.symm h⟩]

noncomputable def weight (Q : Host) (v : V) : Int :=
  (degree Q v : Int) - 8 * keep (support Q v) 1
noncomputable def excess (Q : Host) (v : V) : Int := neighbours Q (weight Q) v
noncomputable def twice (Q : Host) : Int := pairs Q.adj

theorem sum_degree (Q : Host) : total (fun x => (degree Q x : Int)) = twice Q := by
  unfold twice pairs total degree
  induction List.finRange 67 with
  | nil => rfl
  | cons v vs ih => simp [ih]

theorem sum_weight (Q : Host) :
    total (weight Q) = twice Q - 8 * (order Q : Int) := by
  unfold weight order
  rw [total_sub,total_mul,indicator,sum_degree]

theorem incident_weight {Q : Host} {x y : V} (e : Q.adj x y) :
    weight Q y = (degree Q y : Int) - 8 := by
  simp [weight,keep,show support Q y from ⟨x,Q.symm e⟩]

theorem isolated {Q : Host} {v : V} (h : ¬ support Q v) : degree Q v = 0 :=
  count_empty (fun y e => h ⟨y,e⟩)

end Erdos151.Order67.Exterior41
