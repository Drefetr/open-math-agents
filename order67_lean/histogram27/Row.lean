import order67_lean.exterior41.Exterior41

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def Row.size (p : Row) := p.a + p.b + p.c + p.d
def Row.cost (p : Row) := p.b + 2*p.c + 3*p.d
def Row.get (p : Row) (i : Nat) :=
  if i = 0 then p.a else if i = 1 then p.b else if i = 2 then p.c else p.d
def Row.dot (p q : Row) := p.a*q.a + p.b*q.b + p.c*q.c + p.d*q.d
def Row.fits (p q : Row) : Prop := p.a ≤ q.a ∧ p.b ≤ q.b ∧ p.c ≤ q.c ∧ p.d ≤ q.d
def Row.under (p q : Row) : Prop :=
  p.a ≤ q.a ∧ p.a+p.b ≤ q.a+q.b ∧ p.a+p.b+p.c ≤ q.a+q.b+q.c ∧ p.size ≤ q.size
def bin (k : V → Nat) (P : Set67) (i : Nat) : Set67 := fun x => P x ∧ k x = i
noncomputable def hist (k : V → Nat) (P : Set67) : Row :=
  ⟨count (bin k P 0), count (bin k P 1), count (bin k P 2), count (bin k P 3)⟩

end Erdos151.Order67.Weighted27
