import Std

/-! The two-block implication and the extra bare site in the row test. -/

namespace Erdos151.Cut84

/-- Deficit at a budget of at least nine for a domain containing a witness. -/
def deficit (r : Nat) : Nat :=
  if r = 9 then 6 else if r = 10 then 3 else if r = 11 then 1 else 0

theorem floor (r : Nat) (hr : 9 ≤ r) : 12 ≤ r + deficit r := by
  unfold deficit
  split <;> first | omega | split <;> first | omega | split <;> omega

/-- The assumptions refer to actual ranks, order deficits and unused rank.
At zero unused rank one shore has room for a blocked separator vertex. -/
theorem separator {a b j t da db : Nat} (ha : 9 ≤ a) (hb : 9 ≤ b)
    (ua : deficit a ≤ da) (ub : deficit b ≤ db)
    (merge : min a b + 2 + 4 * j + da + db ≤ t)
    (blocked : j = 0 → deficit a + 1 ≤ da ∨ deficit b + 1 ≤ db) :
    15 ≤ t ∧ (t = 15 → j = 0 ∧ (min a b = 11 ∨ min a b = 12) ∧ 12 ≤ max a b) := by
  have fa := floor a ha
  have fb := floor b hb
  have lower : 15 ≤ t := by omega
  refine ⟨lower,?_⟩
  intro eq
  have prop : ∀ r, 9 ≤ r → r ≤ 11 → 1 ≤ deficit r ∧ (r ≤ 10 → 13 ≤ r + deficit r) := by
    intro r h k
    unfold deficit
    split <;> first | omega | split <;> first | omega | split <;> omega
  by_cases aa : a ≤ 11
  · have pa := prop a ha aa
    by_cases bb : b ≤ 11
    · have pb := prop b hb bb
      omega
    · omega
  · by_cases bb : b ≤ 11
    · have pb := prop b hb bb
      omega
    · omega

/-- y is the number of separator labels hit by a common avoidance test.
db is the one-step gap above b. The two order bounds include the new centre. -/
theorem eight {a b y db : Nat} (r : min a b = 11)
    (order : y + 1 ≤ db) (unsignable : y + 1 + 2 ≤ b)
    (shift : db + 2 ≤ a) : y ≤ 8 := by omega

end Erdos151.Cut84

#print axioms Erdos151.Cut84.separator
#print axioms Erdos151.Cut84.eight
