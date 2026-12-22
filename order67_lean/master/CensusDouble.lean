import order67_lean.master.CensusParent
import order67_lean.reduction.Finite

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

theorem count_eq_sum_indicator {α : Type} (P : α → Prop) :
    ∀ l : List α,
      (l.filter (fun x => decide (P x))).length =
        (l.map (fun x => if P x then 1 else 0)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · have hd : decide (P a) = true := decide_eq_true h
      simp only [List.filter_cons, hd, if_true, List.length_cons,
        List.map_cons, List.sum_cons, if_pos h]
      rw [ih]
      omega
    · have hd : decide (P a) = false := decide_eq_false h
      simp only [List.filter_cons, hd, Bool.false_eq_true, if_false,
        List.map_cons, List.sum_cons, if_neg h]
      simpa using ih

theorem sum_map_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_zero {α : Type} (l : List α) :
    (l.map (fun _ : α => 0)).sum = 0 := by
  induction l <;> simp [*]

theorem sum_swap_nat {α : Type} (l m : List α) (f : α → α → Nat) :
    (l.map (fun a => (m.map (fun b => f a b)).sum)).sum =
      (m.map (fun b => (l.map (fun a => f a b)).sum)).sum := by
  induction l generalizing m with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (sum_map_zero m).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add_nat m (fun b => f a b)
      (fun b => (l.map (fun x => f x b)).sum)]
    rw [ih m]

theorem sum_map_le_nat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sum_map_ite_bool {α : Type} (P : α → Prop) (k : Nat) :
    ∀ l : List α,
      (l.map (fun x => if P x then k else 0)).sum =
        k * (l.filter (fun x => decide (P x))).length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · have hd : decide (P a) = true := decide_eq_true h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hd,
        if_true, List.length_cons, if_pos h, ih]
      rw [Nat.mul_succ]
      omega
    · have hd : decide (P a) = false := decide_eq_false h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hd,
        Bool.false_eq_true, if_false, if_neg h, ih, Nat.add_zero, Nat.zero_add]

theorem count_two_eq {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    count (fun x : Fin n => x = a ∨ x = b) = 2 := by
  apply Nat.le_antisymm
  · have h := count_cover_le (S := fun x : Fin n => x = a)
      (T := fun x : Fin n => x = b) (U := fun x => x = a ∨ x = b)
      (fun x hx => hx)
    rw [count_singleton (v := a), count_singleton (v := b)] at h
    exact h
  · have h := count_disjoint_le (S := fun x : Fin n => x = a)
      (T := fun x : Fin n => x = b) (U := fun x => x = a ∨ x = b)
      (fun x hx => Or.inl hx) (fun x hx => Or.inr hx)
      (fun x hx hy => hab (hx.symm.trans hy))
    rw [count_singleton (v := a), count_singleton (v := b)] at h
    exact h

theorem sum_map_bool_ite {α : Type} (p : α → Bool) (k : Nat) (l : List α) :
    (l.map (fun x => if p x then k else 0)).sum = k * (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, if_true,
        List.length_cons, ih]
      rw [Nat.mul_succ]
      omega
    · have hf : p a = false := Bool.eq_false_iff.mpr h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hf,
        Bool.false_eq_true, if_false, if_neg h, ih, Nat.add_zero, Nat.zero_add]

theorem decide_false_classical (b : Bool) :
    @decide (b = false) (Classical.propDecidable _) = !b := by
  cases b <;> simp

theorem pairs_transpose {n : Nat} (R : Fin n → Fin n → Prop) :
    pairs R = pairs (fun j i => R i j) := by
  unfold pairs
  have h1 : ∀ i : Fin n, count (R i) =
      ((List.finRange n).map (fun j => if R i j then 1 else 0)).sum := by
    intro i
    unfold count
    exact count_eq_sum_indicator (fun j => R i j) (List.finRange n)
  have h2 : ∀ j : Fin n, count (fun i => R i j) =
      ((List.finRange n).map (fun i => if R i j then 1 else 0)).sum := by
    intro j
    unfold count
    exact count_eq_sum_indicator (fun i => R i j) (List.finRange n)
  simp only [h1, h2]
  exact sum_swap_nat (List.finRange n) (List.finRange n)
    (fun i j => if R i j then 1 else 0)

end Erdos151.Order67.Master.Region14
