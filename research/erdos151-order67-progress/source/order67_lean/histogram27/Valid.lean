import order67_lean.histogram27.Row

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

noncomputable def cost (k : V → Nat) (P : Set67) : Int :=
  total fun x => keep (P x) (k x : Int)

def Floors (n : Nat) (w : Int) : Prop :=
  n ≤ 13 ∧ (n = 5 → 8 ≤ w) ∧ (n = 6 → 13 ≤ w)

structure Valid (F : Host) (P : Set67) (k : V → Nat) (s w : Nat) : Prop where
  tf : ∀ i j l, ¬ Tri F i j l
  small : ∀ x, P x → k x ≤ 3
  good : ∀ A : Set67, (∀ x, A x → P x) → Independent F A →
    Floors (s + count A) (w + cost k A)

def Real (s w : Nat) (p : Row) : Prop :=
  ∃ (F : Host) (P : Set67) (k : V → Nat), Valid F P k s w ∧ hist k P = p

def Row.cheap (r : Row) (n : Nat) : Nat :=
  (n-r.a) + (n-r.a-r.b) + (n-r.a-r.b-r.c)

def Allowed (s w : Nat) (r : Row) : Prop :=
  s + r.size ≤ 13 ∧
  (s ≤ 5 → 5 ≤ s + r.size → 8 ≤ w + r.cheap (5-s)) ∧
  (s ≤ 6 → 6 ≤ s + r.size → 13 ≤ w + r.cheap (6-s))

end Erdos151.Order67.Weighted27
