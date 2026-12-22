import order67_lean.master.LateBounds
import order67_lean.master.LatePass

/-! Store the upper supply bounds at ten consecutive thresholds in
four-bit fields. A monotonicity check lets a row publish one value per
position regardless of the supply offered at the opposite endpoint. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 Floor125 R13

def LimitAt (t : CapsTree) (p : Nat) : Limit := fun a b h w =>
  atSlot (t.get ((5*a+b)*1048576 + h)) p w

def CapsTree.ledger (t : CapsTree) : Ledger :=
  ⟨LimitAt t 0,LimitAt t 0,LimitAt t 1,LimitAt t 2⟩

theorem limit_mono {t : CapsTree} (h : t.valid = true) {p : Nat} (hp : p < 3)
    {i j : Nat} (le : i ≤ j) (hi : j ≤ 9) (a b c : Nat) :
    LimitAt t p a b c i ≤ LimitAt t p a b c j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    exact this ▸ Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega) (by omega))
    have ok := List.all_eq_true.mp (t.ok h ((5*a+b)*1048576+c)) p (List.mem_range.mpr hp)
    exact of_decide_eq_true (List.all_eq_true.mp ok j (List.mem_range.mpr (by omega)))

def Posted (b : Limit) (d : Nat) (r : Raw) :=
  ∀ u ∈ r.map unpack, u.give < b (d-8) u.b u.h u.need

theorem posted {t : CapsTree} (h : t.valid = true) {p d r} (hp : p < 3)
    (post : Posted (LimitAt t p) d r) : publish (LimitAt t p) d r := by
  intro u hu w e hi
  exact Nat.lt_of_lt_of_le (post u hu) (limit_mono h hp e hi _ _ _)

def evaluate (t : CapsTree) (d : Nat) (r : Raw) :=
  smallOK (LimitAt t 0) d r →
    Posted (LimitAt t 0) d r ∧ (pass (LimitAt t 0) d r →
      Posted (LimitAt t 1) d r ∧ (pass (LimitAt t 1) d r →
        Posted (LimitAt t 2) d r ∧ (pass (LimitAt t 2) d r → covered d r)))

theorem verified {t : CapsTree} (h : t.valid = true) {d r} (eval : evaluate t d r) :
    localOK t.ledger d r := by
  refine ⟨?_,?_⟩
  · intro small
    exact posted h (by decide : 0 < 3) (eval (fun _ _ large _ => by omega)).1
  intro early
  have f := eval early
  refine ⟨posted h (by decide : 0 < 3) f.1,fun one => ?_⟩
  have g := f.2 one
  refine ⟨posted h (by decide : 1 < 3) g.1,fun two => ?_⟩
  have q := g.2 two
  exact ⟨posted h (by decide : 2 < 3) q.1,q.2⟩

end Erdos151.Order67.Master.Joint
