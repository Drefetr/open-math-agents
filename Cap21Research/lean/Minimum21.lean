import Profiles21
import Endpoint179

/-! Sharpness for this particular combination of strict comparison,
    q = 20, β = 16 and the trajectory prices, with all integer cuts.
    This is not a lower bound on the extremal graph problem. -/
namespace Erdos151.Cap21
open Limit

def Closes (n : ℕ) : Prop :=
  (∀ d : ℕ, d ≤ 21 → (n:ℤ)*d < 2*((d:ℤ)*d + flo20 (n-d-1))) ∧
  ∀ s k : ℕ, 20+k ≤ s → s ≤ n → ∀ m : ℤ, -23 ≤ m → m ≤ 13 →
    ∃ b : Bid, Scalar.accepts (atOrder n) b s k m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small {n : ℕ} (lo : n < 173) : ¬ Closes n := by
  have tab : ((List.range 173).all fun a => (List.range 22).any fun d =>
      decide (2*((d:ℤ)*d + flo20 (a-d-1)) ≤ (a:ℤ)*d)) = true := by decide +kernel
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp tab n (List.mem_range.mpr lo))
  exact fun c => not_lt_of_ge (of_decide_eq_true h) (c.1 d (Nat.le_of_lt_succ (List.mem_range.mp hd)))

theorem minimum21 : Closes 179 ∧ ∀ n, Closes n → 179 ≤ n := by
  constructor
  · refine ⟨?_,checked179⟩
    have tab : ((List.range 22).all fun d =>
        decide ((179:ℤ)*d < 2*((d:ℤ)*d + flo20 (179-d-1)))) = true := by decide +kernel
    intro d hd
    exact of_decide_eq_true (List.all_eq_true.mp tab d (List.mem_range.mpr (by omega)))
  · intro n c
    by_contra h
    have : 173 ≤ n := le_of_not_gt fun lo => small lo c
    obtain ⟨b,hb⟩ := c.2 94 35 (by decide) (by omega) (-20) (by decide) (by decide)
    rcases show n = 173 ∨ n = 174 ∨ n = 175 ∨ n = 176 ∨ n = 177 ∨ n = 178 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [impossible173] at hb
      contradiction
    · rw [impossible174] at hb
      contradiction
    · rw [impossible175] at hb
      contradiction
    · rw [impossible176] at hb
      contradiction
    · rw [impossible177] at hb
      contradiction
    · rw [impossible178] at hb
      contradiction

#print axioms minimum21
end Erdos151.Cap21
