import order67_lean.hall27.Prefix
import order67_lean.hall27.Insert
import order67_lean.hall27.Pairs

/-! Contacts at a single exterior position. Three affine bounds on the
price suffice for ordinary columns, avoiding a large list of degree rows. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

theorem price_bounds {d : Nat} (hd : 8 ≤ d ∧ d ≤ 12) :
    price d ≤ 27 ∧ price d ≤ 12 * (d : Int) - 86 ∧ price d ≤ 5 * (d : Int) - 23 := by
  have : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

/-- This includes any prefix of length j, since its sum is at least 8j.
The third price bound is only needed when k=3 and j=1. -/
theorem ordinary {k j : Nat} {D P e m : Int} (other : ¬ (k = 2 ∧ j = 0))
    (p : P ≤ 27*k) (q : P ≤ 12*D - 86*k) (r : P ≤ 5*D - 23*k)
    (nz : 0 ≤ e) (hits : D - 27 + k - j ≤ e) (prefixSum : 8*(j : Int) ≤ m) :
    5 * (P-30) ≤ 60*e + 24*max 0 (m-2*e) := by
  by_cases few : k ≤ 1
  · omega
  by_cases many : 4 ≤ k
  · omega
  by_cases two : k = 2
  · omega
  by_cases marked : 2 ≤ j
  · omega
  omega

noncomputable def prices (G : Host) (S : Set67) (y : V) : Int :=
  total fun x => keep (L G S y x) (price (into G S x))

noncomputable def credits (G : Host) (S : Set67) (y : V) : Int :=
  total fun x => keep (L G S y x) (credit G S x)

variable {G : Host} {S : Set67} {y : V}

theorem column_prices (h : Local27 G S) (out : ¬ S y) :
    prices G S y ≤ 27 * (into G S y : Int) ∧
    prices G S y ≤ 12 * Dsum G S y - 86 * (into G S y : Int) ∧
    prices G S y ≤ 5 * Dsum G S y - 23 * (into G S y : Int) := by
  have c : (into G S y : Int) = total (fun x => keep (L G S y x) 1) :=
    (indicator _).symm
  unfold prices Dsum
  simp only [c,← total_mul,← total_sub]
  refine ⟨total_le ?_,total_le ?_,total_le ?_⟩ <;> intro x <;> by_cases hx : L G S y x
  all_goals try solve | simp [keep,hx]
  all_goals
    have := price_bounds (contact_range h hx.1 out hx.2)
    simp only [keep,if_pos hx]
    omega

theorem prefix_lower (h : Local27 G S) {U : Set67} (sub : ∀ x, U x → S x) :
    8 * (count U : Int) ≤ total (fun x => keep (U x) (into G S x : Int)) := by
  rw [Int.mul_comm,← total_keep]
  apply total_le
  intro x
  by_cases ux : U x
  · have := (degree_range h (sub x ux)).1
    simp only [keep,if_pos ux]
    omega
  · simp [keep,ux]

theorem column_bound (h : Local27 G S) (f : Floors G S) (out : ¬ S y) :
    col G S y ≤ 150 + (120 * Dsum G S y - 5 * prices G S y + credits G S y) := by
  by_cases pair : into G S y = 2 ∧ into (marked G) S y = 0
  · have loss := loss_bound G S y
    have special := pair_bound h out (pays h f) (fun _ => credit_low h f)
      (common_bound G S y) pair.1 pair.2
    unfold prices credits
    omega
  obtain ⟨p,q,r⟩ := column_prices h out
  obtain ⟨U,sub,num,ord,_⟩ := sorted_prefix G S y
  have loss := prefix_loss h num ord
  dsimp only at loss
  have m := prefix_lower (U := U) h (fun x u => (sub x u).1)
  rw [num] at m
  let e := max 0 (Dsum G S y - 27 + (into G S y : Int) - into (marked G) S y)
  have simple := ordinary (e := e) pair p q r (by unfold e; omega) (by unfold e; omega) m
  unfold e at simple
  have nn : 0 ≤ credits G S y := by
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro x
    by_cases hx : L G S y x
    · simpa only [keep,if_pos hx] using credit_nonneg h f hx.1
    · simp [keep,hx]
  omega

end Erdos151.Order67.LocalHall
