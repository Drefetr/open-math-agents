import Std

/-!
The pair test for the literal digit requests. Each argument of 'Profile' is
membership of one anchor in the corresponding row, including membership of
the right mate after transport. The paper and check.py derive the premises
from the site sets. This file checks the propositional reduction.
-/

namespace Erdos151.Redirect91

structure Profile where
  one : Prop
  two : Prop
  three : Prop
  four : Prop

def Edges (a b : Profile) : Prop :=
  ¬ (a.one ∧ a.two) ∧ ¬ (a.one ∧ a.three) ∧ ¬ (a.three ∧ a.four) ∧
  ¬ (b.one ∧ b.two) ∧ ¬ (b.two ∧ b.four) ∧ ¬ (b.three ∧ b.four) ∧
  ¬ (a.three ∧ b.two)

/-- The indicated single requests, then the five-set split if required.
Each disjunction uses the entire opposite column. -/
def Necessary (split : Prop) (a b : Profile) : Prop :=
  (a.one → b.one) ∧                    -- 0359
  (a.two → b.two) ∧                    -- 678A
  (a.three → b.two ∨ b.three) ∧        -- 127
  (a.four → b.one ∨ b.four) ∧          -- 348A
  (a.four → b.two ∨ b.four) ∧          -- 478A
  (b.one → a.one ∨ a.three) ∧          -- 039A
  (b.one → a.one ∨ a.four) ∧           -- 389A
  (b.two → a.two ∨ a.three) ∧          -- 016
  (b.three → a.three) ∧                -- 023A
  (b.four → a.four) ∧                  -- 4578
  (split → ¬ (a.one ∧ b.four))

def Aligned (split : Prop) (a b : Profile) : Prop :=
  (a.one ↔ b.one) ∧ (a.two ↔ b.two) ∧
  (a.three ↔ b.three) ∧ (a.four ↔ b.four) ∧
  ¬ (a.two ∧ a.three) ∧ (split → ¬ (a.one ∧ a.four))

theorem literal_profile (split : Prop) (a b : Profile) (h : Edges a b) :
    Necessary split a b ↔ Aligned split a b := by
  unfold Edges at h
  unfold Necessary Aligned
  grind

/-- Doubled pair count under the residual hypotheses with degree at most seven.
The graph argument supplies the three bounds on n, contacts and covered pairs. -/
theorem degree_seven_impossible (p n contacts : Int)
    (order : 3 * p + 4 ≤ n) (budget : contacts ≤ 7 * (p - 1))
    (cover : (p - 1) * (p - 2) ≤ 8 * contacts - 14 * n + 12) : False := by
  have sq : 0 ≤ (2 * p - 17) * (2 * p - 17) := by
    rcases Int.le_total 0 (2 * p - 17) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have eq : (2 * p - 17) * (2 * p - 17) + 119 =
      4 * ((p - 1) * (p - 2) - 14 * p + 100) := by grind
  omega

#print axioms literal_profile
#print axioms degree_seven_impossible

end Erdos151.Redirect91
