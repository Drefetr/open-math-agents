import order67_lean.lower33.Lower33

/-! The score side of the lower price systems. All degrees, labels and link
parameters are taken at one host. No upper bound on E occurs in the full price. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41

def scale : Int := 100000000

def theta (b : Nat) : Int :=
  if b = 11 then 3 else if b = 12 then 7 else if b = 13 then 14 else 0

/-- Three times a vertex contribution to W'. -/
def width (d b k : Nat) : Int :=
  let h := d-b
  3 * ((d : Int) + b - (if k+1 = h then ((h-3 : Nat) : Int) else 0)) -
    (if h = 2 then 2 else 0)

noncomputable def width3 (G : Host) (k : V → Nat) : Int :=
  Exterior41.total fun x => width (degree G x) (bareDegree G x) (k x)

noncomputable def psi (G : Host) : Int :=
  Exterior41.total fun x => theta (bareDegree G x)

def bonus (e : Int) : Int := if e < 16 then 81 else if e < 24 then 113 else 137

/-- L must be the loss for (supportSize G, exc (J G), debt G) in the
same price. Lean 24 supplies this inequality for the chosen link sizes. -/
def DeletionRow (G : Host) (k : V → Nat) (weighted : Bool) (L : Int) : Prop :=
  if weighted then
    13 * (width3 G k + 3 * (L - 1336)) ≥
      3 * (psi G - bonus (Lower33.exc (Lower33.J G)))
  else width3 G k + 3 * (L - 1336) ≥ 0

noncomputable def score (G : Host) (k : V → Nat) (weighted : Bool) (L : Int) : Int :=
  13 * width3 G k - (if weighted then 3 * psi G else 0) +
    (39 * L + (if weighted then 3 * bonus (Lower33.exc (Lower33.J G)) else 0))

theorem pays {G : Host} {k : V → Nat} {w : Bool} {L : Int}
    (row : DeletionRow G k w L) : 39 * 1336 ≤ score G k w L := by
  cases w <;> simp only [score, DeletionRow, Bool.false_eq_true, if_false, if_true] at * <;> omega

/-- A common consumer for signed, scaled upper bounds. Both sides must refer
to the same score. Price tables supply the first argument, graph lemmas the last. -/
theorem exclude {value target upper : Int}
    (cert : scale * (value - target) ≤ upper) (neg : upper < 0)
    (graph : target ≤ value) : False := by
  unfold scale at cert
  omega

end Erdos151.Order67.LowerPrices
