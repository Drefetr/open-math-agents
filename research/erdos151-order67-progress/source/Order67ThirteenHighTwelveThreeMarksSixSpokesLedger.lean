import Mathlib.Data.Nat.Basic

/-! Terminal orders for three marks and at most six unmarked low spokes. -/
namespace Erdos151.Order67.AfterIsolation

theorem six_spoke_mark_order {n f w k loss retained raw : Nat}
    (hf : (n = 9 ∧ f = 52) ∨ (n = 10 ∧ f = 63) ∨
      (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84))
    (hk : k ≤ 2) (hw : w ≤ 2*(n-8)) (hr : 16 ≤ retained+n)
    (hFloor : f+(14-n)+loss ≤ raw) (hRaw : raw+k ≤ 5*n+4*w)
    (hIso : f+6+retained+(w-k)+loss ≤ 5*n+28+3*k) :
    n = 11 ∧ w = 6 ∧ k = 2 ∧ retained = 5 ∧ loss = 0 ∧ raw = 77 := by
  rcases hf with h|h|h|h <;> omega

theorem six_spoke_nine_orders {n f w k loss retained raw : Nat}
    (hf : (n = 9 ∧ f = 52) ∨ (n = 10 ∧ f = 63) ∨
      (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84))
    (hk : k ≤ 3) (hw : w ≤ 3+2*(n-9)) (hr : 15 ≤ retained+n)
    (hFloor : f+(16-n)+loss ≤ raw) (hRaw : raw+k ≤ 5*n+4*w)
    (hIso : f+6+retained+(w-k)+loss ≤ 5*n+26+3*k) :
    (n = 10 ∧ w = 5 ∧ k = 1 ∧ loss = 0 ∧ raw = 69) ∨
    (n = 11 ∧ w = 7 ∧ k = 3 ∧ loss ≤ 1 ∧ 79+loss ≤ raw) := by
  rcases hf with h|h|h|h <;> omega

#print axioms six_spoke_mark_order
#print axioms six_spoke_nine_orders
end Erdos151.Order67.AfterIsolation
