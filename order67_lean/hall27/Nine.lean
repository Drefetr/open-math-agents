import order67_lean.hall27.NineThree
import order67_lean.hall27.NineFour

/-! At nine anchors a group of size r costs at least r−2. Every
triangle-free base on twelve or thirteen positions has the required
degree sum. No graph catalogue is used. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {A W T : Set67} {B : V → Set67}

theorem NineData.impossible (h : NineData F W T) : False := by
  have := h.missed_size
  have cases : count (missed F W T) = 3 ∨ count (missed F W T) = 4 ∨
      count (missed F W T) = 5 := by omega
  exact cases.elim h.not_three (fun e => e.elim h.not_four h.not_five)

theorem nine_cap (h : GroupData F A W B) (d : count A = 9) :
    (count W = 13 → budget A B ≤ 18) ∧ (count W = 12 → budget A B ≤ 26) := by
  have a := base_alpha h
  rw [d] at a
  have cap (lo : 12 ≤ count W) := budget_charge h (by
    intro x ax
    apply repeat_charge
    intro T sub n
    apply Classical.byContradiction
    intro no
    apply NineData.impossible (F := F) (W := W) (T := T)
    refine ⟨h.triangleFree,a,?_,n,no,lo⟩
    intro C U ct uw ind avoid
    have := one_group h ax (C := C) (U := U) (fun i ci => sub i (ct i ci)) uw ind avoid
    omega)
  constructor
  · intro z
    have deg := degree_sum_lower (r := 3) h.triangleFree (alpha_three h.triangleFree) a
    have b := cap (by omega)
    rw [z] at deg
    rw [d,z] at b
    omega
  · intro z
    have deg := density12 h.triangleFree a z
    have b := cap (by omega)
    rw [d,z] at b
    omega

theorem nine (h : GroupData F A W B) (d : count A = 9) :
    (count W = 13 → budget A B ≤ 23) ∧ (count W = 12 → budget A B ≤ 26) :=
  ⟨fun n => Int.le_trans ((nine_cap h d).1 n) (by decide),(nine_cap h d).2⟩

end Erdos151.Order67.LocalHall
