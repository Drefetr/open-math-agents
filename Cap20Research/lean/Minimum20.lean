import Profiles20
import Endpoint162

/-! Sharpness for this particular combination of strict comparison,
    q = 20, β = 16 and the trajectory prices, with all integer cuts.
    This is not a lower bound on the extremal graph problem. -/
namespace Erdos151.Cap20
open Limit

def Closes (n : ℕ) : Prop :=
  (∀ d : ℕ, d ≤ 20 → (n:ℤ)*d < 2*((d:ℤ)*d + flo19 (n-d-1))) ∧
  ∀ s k : ℕ, 20+k ≤ s → s ≤ n → ∀ m : ℤ, -21 ≤ m → m ≤ 12 →
    ∃ b : Bid, Scalar.accepts (atOrder n) b s k m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small {n : ℕ} (lo : n < 160) : ¬ Closes n := by
  have tab : ((List.range 160).all fun a => (List.range 21).any fun d =>
      decide (2*((d:ℤ)*d + flo19 (a-d-1)) ≤ (a:ℤ)*d)) = true := by decide +kernel
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp tab n (List.mem_range.mpr lo))
  exact fun c => not_lt_of_ge (of_decide_eq_true h) (c.1 d (Nat.le_of_lt_succ (List.mem_range.mp hd)))

theorem minimum20 : Closes 162 ∧ ∀ n, Closes n → 162 ≤ n := by
  constructor
  · refine ⟨?_,checked162⟩
    have tab : ((List.range 21).all fun d =>
        decide ((162:ℤ)*d < 2*((d:ℤ)*d + flo19 (162-d-1)))) = true := by decide +kernel
    intro d hd
    exact of_decide_eq_true (List.all_eq_true.mp tab d (List.mem_range.mpr (by omega)))
  · intro n c
    by_contra h
    have : 160 ≤ n := le_of_not_gt fun lo => small lo c
    obtain ⟨b,hb⟩ := c.2 70 26 (by decide) (by omega) (-18) (by decide) (by decide)
    rcases show n = 160 ∨ n = 161 by omega with rfl | rfl
    · rw [impossible160] at hb
      contradiction
    · rw [impossible161] at hb
      contradiction

#print axioms minimum20
end Erdos151.Cap20
