import Order67G11ZeroPay

/-! Applying a passing plan to all anchors. Every positive demand refers
to an edge of the same labelled graph, with actual supporting anchors. -/
namespace Erdos151.Order67.G11.ZeroCover
open Finset G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

namespace Data
variable {n : Nat} (D : Data n) {g : Link n}

def Covered (bits : Nat) : Prop :=
  ∀ i j : Fin n, atBit bits i j = true → (D.supports (i,j)).Nonempty

theorem swapped {i j : Fin n} (h : (D.supports (i,j)).Nonempty) :
    (D.supports (j,i)).Nonempty := by
  obtain ⟨y,mem⟩ := h
  obtain ⟨inS,a,b⟩ := (D.supports_iff _ _).mp mem
  exact ⟨y,(D.supports_iff _ _).mpr ⟨inS,b,a⟩⟩

private theorem add {i j : Fin n} {bits : Nat} (small : n ≤ 9)
    (yes : D.Covered bits) (h : (D.supports (i,j)).Nonempty) :
    D.Covered (put bits i j) := by
  intro a b ab
  simp only [atBit,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ab
  rcases ab with (old | one) | two
  · exact yes a b old
  · unfold idx at one
    have : a = i := Fin.ext (by omega)
    have : b = j := Fin.ext (by omega)
    subst a b
    exact h
  · unfold idx at two
    have : a = j := Fin.ext (by omega)
    have : b = i := Fin.ext (by omega)
    subst a b
    exact D.swapped h

private theorem per_edge {bits : Nat} (yes : D.Covered bits) (w : Nat) (e : Edge n) :
    2 * (if atBit bits e.1 e.2 then val w e else 0) ≤ ∑ y ∈ D.S, D.point w y e := by
  by_cases h : atBit bits e.1 e.2
  · have pos : 0 < (D.supports e).card := card_pos.mpr (yes _ _ h)
    have sub : D.supports e ⊆ D.S := filter_subset _ _
    simp only [h,if_true,point,sum_ite_mem,inter_eq_right.mpr sub,sum_const,smul_eq_mul,fee,repeated]
    by_cases many : 2 ≤ (D.supports e).card
    · simpa [many] using Nat.mul_le_mul_right (val w e) many
    · have exactOne : (D.supports e).card = 1 := by omega
      simp [exactOne]
  · simp [h]

private theorem collect {bits : Nat} (yes : D.Covered bits) (w : Nat) (es : List (Edge n)) :
    2 * (es.map fun e => if atBit bits e.1 e.2 then val w e else 0).sum ≤
      ∑ y ∈ D.S, (es.map (D.point w y)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,Nat.mul_add]
    exact Nat.add_le_add (D.per_edge yes w e) ih

variable {D}

theorem Valid.bound (good : D.Valid g) {w claim : Nat}
    (ok : localTest g w = true) (yes : D.Covered claim) :
    revenue g w claim ≤ 24 * ∑ y ∈ D.S, D.cost y := by
  have h := (D.collect yes w (edges g)).trans (sum_le_sum (good.upper ok))
  rw [← mul_sum] at h
  unfold revenue
  omega

private theorem finish (small : n ≤ 9) (good : D.Valid g) {ws extra : List Nat}
    {b : Nat} (budget : ∑ y ∈ D.S, D.cost y ≤ b)
    (localOk : ws.all (localTest g) = true)
    (p : Plan n) {claim : Nat} (yes : D.Covered claim)
    (plan : inspect g ws extra b claim p = true) :
    ∃ mask ∈ extra, D.Covered mask := by
  induction p generalizing claim with
  | one i j k p ih =>
    simp only [inspect,Bool.and_eq_true,Bool.not_eq_true'] at plan
    have h := good.needs_support i j k plan.1.1
    have hit := h.resolve_right (fun no => Bool.false_ne_true (plan.1.2.symm.trans no.1))
    exact ih (D.add small yes hit.2) plan.2
  | either i j k p q ih ik =>
    simp only [inspect,Bool.and_eq_true] at plan
    rcases good.needs_support i j k plan.1.1 with left | right
    · exact ih (D.add small yes left.2) plan.1.2
    · exact ik (D.add small yes right.2) plan.2
  | use w =>
    simp only [inspect,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at plan
    exact (plan.2.not_ge ((good.bound (List.all_eq_true.mp localOk w plan.1) yes).trans
      (Nat.mul_le_mul_left _ budget))).elim
  | save mask =>
    simp only [inspect,Bool.and_eq_true,List.contains_iff_mem] at plan
    refine ⟨mask,plan.1,fun i j h => yes i j ?_⟩
    have k := List.all_eq_true.mp (List.all_eq_true.mp plan.2 i (List.mem_finRange i))
      j (List.mem_finRange j)
    simpa [h] using k

theorem apply_check {c b : Nat} {ws extra : List Nat} {p : Plan n}
    (tested : check n c b ws extra p = true)
    (small : n ≤ 9) (good : D.Valid (adj n c)) (budget : ∑ y ∈ D.S, D.cost y ≤ b) :
    ∃ mask ∈ extra, D.Covered mask :=
  finish small good budget (Bool.and_eq_true_iff.mp tested).1 p
    (by simp [Covered,atBit]) (Bool.and_eq_true_iff.mp tested).2

#print axioms Valid.bound
#print axioms apply_check
end Data
end Erdos151.Order67.G11.ZeroCover
