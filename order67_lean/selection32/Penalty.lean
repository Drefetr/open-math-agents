import Init

namespace Erdos151.Order67.Selection32

/-- Monotone upper envelope for the surplus on the inserted spokes. -/
def q (s : Nat) : Nat :=
  if s ≤ 3 then 0 else if s ≤ 5 then 2 else if s = 6 then 3 else 5

theorem q_mono {s j : Nat} (h : s ≤ j) : q s ≤ q j := by
  unfold q
  split <;> split <;> repeat first | omega | split

end Erdos151.Order67.Selection32
