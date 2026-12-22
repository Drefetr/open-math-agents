import Order67G11TenRootTests
import Order67G11TenRootFiniteCheck
import Order67G11ZeroTotal

/-! Instantiating the local price check on the exact set of repeated
edges. A charge can be paid by either the cost or the incidence column. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten.Finite
open Finset ZeroCover G11Core.Nine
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
    · simp only [List.filter_cons,h,Bool.false_eq_true,if_false,sublists,List.mem_append]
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

variable (D : Data n)

def fee (w : Nat) (e : Edge n) := if D.repeated e then price w e else 2*price w e
def point (w : Nat) (y : V) (e : Edge n) := if y ∈ D.supports e then fee D w e else 0
def unitCost (inc : Bool) (y : V) := if inc then (D.nodes y).length else D.cost y

private theorem cost_eq (y : V) (hy : y ∈ D.S) (w : Nat) (es : List (Edge n)) :
    (es.map (point D w y)).sum =
      ((es.filter (within (D.nodes y))).map (fee D w)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : within (D.nodes y) e
    · simp only [h,if_true,List.map_cons,List.sum_cons,point,(D.covers_iff y hy e).mp h]
    · have k := mt (D.covers_iff y hy e).mpr h
      simp only [h,Bool.false_eq_true,if_false,point,k,zero_add]

variable {D} {g : Link n} {on off : List (Edge n)} {w : Nat} {inc : Bool}

theorem upper (good : D.Valid g) (test : priced g on off inc w = true)
    (yes : ∀ e ∈ on, D.repeated e = true) (no : ∀ e ∈ off, D.repeated e = false)
    (y : V) (hy : y ∈ D.S) :
    ((edges g).map (point D w y)).sum ≤ 8192*unitCost D inc y := by
  let E := (edges g).filter (within (D.nodes y))
  let R := E.filter D.repeated
  have row := List.all_eq_true.mp test (D.nodes y) (filtered_mem _ _)
  rw [good.free y hy,Bool.false_or] at row
  have allowed : allowedRow on off E R = true := by
    apply List.all_eq_true.mpr
    intro e he
    simp only [R,List.contains_iff_mem,List.mem_filter,he,true_and,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true']
    constructor
    · by_cases h : e ∈ on
      · exact Or.inr (yes e h)
      · left; simpa
    · by_cases h : e ∈ off
      · right; simp [no e h]
      · left; simpa
  have h := List.all_eq_true.mp row R (filtered_mem D.repeated E)
  rw [allowed,Bool.not_true,Bool.false_or] at h
  obtain ⟨U,mem,hit,away⟩ := (show ∃ U ∈ sublists (D.nodes y),
      (4 ≤ U.length ∨ due w E R ≤ 8192*(if inc then (D.nodes y).length else U.length)) ∧
        ∀ e ∈ R, within U e = false from by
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
  have same : E.map (fee D w) =
      E.map (fun e => if R.contains e then price w e else 2*price w e) := by
    refine List.map_congr_left fun e he => ?_
    simp only [R,fee,List.contains_iff_mem,List.mem_filter,he,true_and]
  rw [cost_eq D y hy]
  change (E.map _).sum ≤ _
  rw [same]
  exact paid.trans (Nat.mul_le_mul_left _ (by unfold unitCost; split <;> omega))

end Erdos151.Order67.G11.PureAnchor.Ten.Finite
