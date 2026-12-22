import Lean.Elab.Tactic.Omega

/-! Centered rank arithmetic for four eight-spoke leaves in two bare pairs. -/

namespace Erdos151.Order67

/-- A T terminal has at most two selected marks, at least one shortage per
omitted mark, and at least one spoke-deficit unit per selected nonmark.
The marked and raw bounds rule out every terminal through XII. -/
theorem four_mark_two_pair_t_terminal_impossible
    (m w k : Nat)
    (hMoves : m ≤ 2) (hWidth : w ≤ 3 + 2 * m)
    (hWSize : w ≤ 10 + m) (hKWidth : k ≤ w) (hK : k ≤ 2)
    (hRaw : (if m = 0 then 63 else if m = 1 then 74 else 84) + (8 - m) + k ≤
      5 * (10 + m - w) + 10 * w)
    (hMarked : m = 2 → (w - k) + (4 - k) ≤ w - 1) : False := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with hm | hm | hm
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    have hCost := hMarked rfl
    omega

/-- With no T, each selected grade-ten nonmark uses one extra unit of
spoke deficit above the nonmark baseline. The raw and marked terminal
budgets force full XII width, exactly two marks, and exact grade and
shortage budgets. The excess includes every off-center contribution. -/
theorem four_mark_two_pair_no_t_leaf_rank
    (m w k tens grade deficit shortage excess : Nat)
    (hMoves : m ≤ 3) (hWidth : w ≤ 1 + 2 * m)
    (hWSize : w ≤ 9 + m) (hKWidth : k ≤ w) (hK : k ≤ 2)
    (hTens : tens ≤ w - k)
    (hGrade : grade ≤ 9 * w + tens)
    (hDeficit : w - k + tens ≤ deficit)
    (hShortage : 3 - k ≤ shortage)
    (hMarked11 : m = 2 → deficit + shortage ≤ w + 3)
    (hMarked12 : m = 3 → deficit + shortage ≤ w - 1)
    (hRaw : (if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84) +
      (7 - m) + excess ≤ 5 * (9 + m - w) + grade) :
    m = 3 ∧ w = 7 ∧ k = 2 ∧ tens = 0 ∧ grade = 63 ∧
      deficit = 5 ∧ shortage = 1 ∧ excess = 0 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with hm | hm | hm | hm
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    have hCost := hMarked11 rfl
    omega
  · subst m
    simp at hRaw
    have hCost := hMarked12 rfl
    omega

end Erdos151.Order67
