import Mathlib

/-! Finite low-count split for the four high spokes of a local `(9,5)` center.

The manuscript reduces the two degree-eight spoke counts to `{2,3}`, the two
degree-nine spoke counts to `[3,5]`, and their total to at least fourteen.
After ordering each pair, exactly these six profiles remain.
-/

namespace Erdos151.Order67.ElevenHighThirteen

theorem thirteen_ten_selected_center_spoke_low_profiles
    {cp cq ca cb : ℕ}
    (hcpLo : 2 ≤ cp) (hcpHi : cp ≤ 3)
    (hcqLo : 2 ≤ cq) (hcqHi : cq ≤ 3)
    (hPairLo : 5 ≤ cp + cq) (hPairOrder : cp ≤ cq)
    (hcaLo : 3 ≤ ca) (hcaHi : ca ≤ 5)
    (hcbLo : 3 ≤ cb) (hcbHi : cb ≤ 5)
    (hSpokeOrder : ca ≤ cb)
    (hTotal : 14 ≤ cp + cq + ca + cb) :
    (cp, cq, ca, cb) = (2, 3, 4, 5) ∨
    (cp, cq, ca, cb) = (2, 3, 5, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 3, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 4, 4) ∨
    (cp, cq, ca, cb) = (3, 3, 4, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 5, 5) := by
  interval_cases cp <;> interval_cases cq <;>
    interval_cases ca <;> interval_cases cb <;> simp_all

#print axioms thirteen_ten_selected_center_spoke_low_profiles

end Erdos151.Order67.ElevenHighThirteen
