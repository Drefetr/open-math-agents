import Order67G11ZeroCheck
import Order67G11PureAnchorSupport

/-! The local check applies to the actual repeated edges on every
anchor. Summing its prices leaves at least twice the indicated weight
on each supported edge, including edges supported more than twice. -/
namespace Erdos151.Order67.G11.ZeroCover
open Finset G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

variable {n : Nat}

private theorem filtered_mem {α : Type} (p : α → Bool) (xs : List α) :
    xs.filter p ∈ sublists xs := by
  induction xs with
  | nil => simp [sublists]
  | cons a xs ih =>
    by_cases h : p a
    · simp only [List.filter_cons,h,if_true,sublists,List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · simp only [List.filter_cons,h,sublists,List.mem_append]
      exact Or.inl ih

private theorem included {α : Type} {xs ys : List α} (h : ys ∈ sublists xs) :
    ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    simp [sublists] at h
    exact h ▸ List.Sublist.refl _
  | cons a xs ih =>
    rw [sublists,List.mem_append] at h
    rcases h with h | h
    · exact List.Sublist.cons a (ih h)
    · obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
      exact List.Sublist.cons_cons a (ih m)

structure Data (n : Nat) where
  S : Finset V
  belongs : V → Fin n → Bool
  cost : V → Nat

namespace Data

variable (D : Data n)

def supports (e : Edge n) := D.S.filter fun y => D.belongs y e.1 && D.belongs y e.2
def repeated (e : Edge n) := decide (2 ≤ (D.supports e).card)
def nodes (y : V) := (List.finRange n).filter (D.belongs y)

theorem supports_iff (e : Edge n) (y : V) :
    y ∈ D.supports e ↔ y ∈ D.S ∧ D.belongs y e.1 = true ∧ D.belongs y e.2 = true := by
  simp [supports]

theorem nodes_iff (y : V) (i : Fin n) : i ∈ D.nodes y ↔ D.belongs y i = true := by
  simp [nodes]

theorem covers_iff (y : V) (hy : y ∈ D.S) (e : Edge n) :
    within (D.nodes y) e = true ↔ y ∈ D.supports e := by
  simp only [within,Bool.and_eq_true,List.contains_iff_mem,nodes_iff,supports_iff,hy,true_and]

structure Valid (g : Link n) : Prop where
  small : ∀ y ∈ D.S, D.cost y ≤ 3
  free : ∀ y ∈ D.S, triangle g (D.nodes y) = false
  capacity : ∀ y ∈ D.S, ∀ U : List (Fin n), U.Nodup → U ⊆ D.nodes y →
    (∀ e ∈ edges g, within U e = true → (D.supports e).card ≤ 1) → U.length ≤ D.cost y
  needs_support : ∀ i j k, needs g i j k = true →
    (g i j = true ∧ (D.supports (i,j)).Nonempty) ∨
    (g i k = true ∧ (D.supports (i,k)).Nonempty)

def fee (w : Nat) (e : Edge n) := if D.repeated e then val w e else 2*val w e

def point (w : Nat) (y : V) (e : Edge n) := if y ∈ D.supports e then D.fee w e else 0

private theorem cost_eq (y : V) (hy : y ∈ D.S) (w : Nat) (es : List (Edge n)) :
    (es.map (D.point w y)).sum =
      ((es.filter (within (D.nodes y))).map (D.fee w)).sum := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : within (D.nodes y) a
    · simp only [h,if_true,List.map_cons,List.sum_cons,point,(D.covers_iff y hy a).mp h]
    · have k := mt (D.covers_iff y hy a).mpr h
      simp only [h,Bool.false_eq_true,if_false,point,k,zero_add]

variable {D} {g : Link n} {w : Nat}

theorem Valid.upper (good : D.Valid g) (test : localTest g w = true) (y : V) (hy : y ∈ D.S) :
    ((edges g).map (D.point w y)).sum ≤ 48*D.cost y := by
  let E := (edges g).filter (within (D.nodes y))
  let R := E.filter D.repeated
  have row := List.all_eq_true.mp test (D.nodes y) (filtered_mem _ _)
  rw [good.free y hy,Bool.false_or] at row
  obtain ⟨U,mem,hit,away⟩ := (show ∃ U ∈ sublists (D.nodes y),
      ((4 ≤ U.length ∨ (E.map fun e => if R.contains e then val w e else 2*val w e).sum ≤
        48*U.length) ∧ ∀ e ∈ R, within U e = false) from by
    have h := List.all_eq_true.mp row R (filtered_mem D.repeated E)
    simpa only [List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] using h)
  have sub := included mem
  have nodup : U.Nodup := sub.trans List.filter_sublist |>.nodup (List.nodup_finRange n)
  have cap : U.length ≤ D.cost y := by
    refine good.capacity y hy U nodup sub.subset ?_
    intro e he inU
    by_contra! many
    have inside : within (D.nodes y) e = true := by
      simp only [within,Bool.and_eq_true,List.contains_iff_mem] at inU ⊢
      exact ⟨sub.subset inU.1,sub.subset inU.2⟩
    have repeated : D.repeated e = true := decide_eq_true (show 2 ≤ (D.supports e).card by omega)
    have m : e ∈ R := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he,inside⟩,repeated⟩
    exact Bool.false_ne_true ((away e m).symm.trans inU)
  have little := good.small y hy
  have paid := hit.resolve_left (by omega)
  have same : E.map (D.fee w) = E.map (fun e => if R.contains e then val w e else 2*val w e) := by
    refine List.map_congr_left fun e he => ?_
    simp only [R,fee,List.contains_iff_mem,List.mem_filter,he,true_and]
  rw [D.cost_eq y hy]
  exact (congrArg List.sum same).le.trans (paid.trans (Nat.mul_le_mul_left _ cap))

end Data
end Erdos151.Order67.G11.ZeroCover
