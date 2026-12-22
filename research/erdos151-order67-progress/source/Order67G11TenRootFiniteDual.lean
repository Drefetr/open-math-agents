import Order67G11TenRootFinitePay

/-! Sum each price over its supporting anchors and interpret the
branches using the actual support count in the same cover data. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten.Finite
open Finset ZeroCover G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

variable {n : Nat} {D : Data n} {g : Link n} {bits : Nat} {on off : List (Edge n)}

private theorem per_edge (yes : D.Covered bits) (pos : ∀ e ∈ on, D.repeated e = true)
    (w : Nat) (e : Edge n) :
    2 * (if atBit bits e.1 e.2 || on.contains e then price w e else 0) ≤
      ∑ y ∈ D.S, point D w y e := by
  by_cases h : (atBit bits e.1 e.2 || on.contains e) = true
  · have p : 0 < (D.supports e).card := by
      rcases Bool.or_eq_true_iff.mp h with a|b
      · exact card_pos.mpr (yes _ _ a)
      · exact lt_of_lt_of_le (by decide : 0 < 2)
          (of_decide_eq_true (pos e (List.contains_iff_mem.mp b)))
    have sub : D.supports e ⊆ D.S := filter_subset _ _
    simp only [h,if_true,point,sum_ite_mem,inter_eq_right.mpr sub,sum_const,smul_eq_mul,
      fee,Data.repeated]
    by_cases many : 2 ≤ (D.supports e).card
    · simpa [many] using Nat.mul_le_mul_right (price w e) many
    · have exactOne : (D.supports e).card = 1 := by omega
      simp [exactOne]
  · rw [if_neg h,mul_zero]; exact Nat.zero_le _

private theorem collect (yes : D.Covered bits) (pos : ∀ e ∈ on, D.repeated e = true)
    (w : Nat) (es : List (Edge n)) :
    2 * (es.map fun e => if atBit bits e.1 e.2 || on.contains e then price w e else 0).sum ≤
      ∑ y ∈ D.S, (es.map (point D w y)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,Nat.mul_add]
    exact Nat.add_le_add (per_edge yes pos w e) ih

theorem lower (good : D.Valid g) (yes : D.Covered bits) {inc : Bool} {goal : Nat}
    (t : Dual n) (pos : ∀ e ∈ on, D.repeated e = true)
    (neg : ∀ e ∈ off, D.repeated e = false)
    (ok : audit g bits inc goal on off t = true) :
    goal ≤ ∑ y ∈ D.S, unitCost D inc y := by
  induction t generalizing on off with
  | leaf w =>
    obtain ⟨paid,test⟩ := Bool.and_eq_true_iff.mp ok
    have h := (collect yes pos w (edges g)).trans (sum_le_sum (upper good test pos neg))
    rw [← mul_sum] at h
    have bound : 4096 * (goal-1) < earns g bits on w := of_decide_eq_true paid
    unfold earns at bound
    omega
  | branch e y z ih ik =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    cases h : D.repeated e with
    | true => exact ih (by rw [List.forall_mem_cons]; exact ⟨h,pos⟩) neg a
    | false => exact ik pos (by rw [List.forall_mem_cons]; exact ⟨h,neg⟩) b

theorem incidence_sum (D : Data n) :
    (∑ y ∈ D.S, unitCost D true y) = ∑ i, incidence D i := by
  have eq (y) : unitCost D true y = (univ.filter (fun i => D.belongs y i)).card := by
    have nd : (D.nodes y).Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
    have he : (D.nodes y).toFinset = univ.filter (fun i => D.belongs y i) := by
      ext i; simp [D.nodes_iff]
    rw [← he,List.toFinset_card_of_nodup nd]
    rfl
  simp_rw [eq,incidence,card_filter]
  exact sum_comm

#print axioms lower
#print axioms incidence_sum
end Erdos151.Order67.G11.PureAnchor.Ten.Finite
