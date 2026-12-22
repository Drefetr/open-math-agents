import order67_lean.histogram27.Prefix

namespace Erdos151.Order67.Weighted27

def Row.drop (p : Row) (i : Nat) : Row :=
  ⟨p.a - (if i = 0 then 1 else 0), p.b - (if i = 1 then 1 else 0),
   p.c - (if i = 2 then 1 else 0), p.d - (if i = 3 then 1 else 0)⟩

def Row.sub (p r : Row) : Row :=
  ⟨p.a - r.a, p.b - r.b, p.c - r.c, p.d - r.d⟩

/-- A candidate neighbourhood of one root, with no cut condition at that root. -/
def Visit (s w : Nat) (p : Row) (i : Nat) (r : Row) : Prop :=
  0 < p.get i ∧ r.fits (p.drop i) ∧ Allowed s w r ∧ Real (s+1) (w+i) ((p.drop i).sub r)

end Erdos151.Order67.Weighted27
