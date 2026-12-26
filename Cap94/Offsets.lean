import GeneralDirectPrices

/-! Affine reference contributions to a two-step incidence count. -/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

/-- Reference contributions for a bare first edge into and out of the
target set, and likewise for a marked first edge. -/
structure Offset where
  inside : Int
  outside : Int
  markedIn : Int
  markedOut : Int

namespace CutRow

def barePrice (x : CutRow) : Int := 2*(x.a : Int) - if x.a = 0 then 2 else 0
def markedPrice (x : CutRow) : Int := 2*(x.a : Int) + x.q

def bareAbove (x : CutRow) (p : Offset) : Int :=
  max 0 (x.barePrice - if x.live then p.inside else p.outside)

def markedAbove (x : CutRow) (p : Offset) : Int :=
  max 0 (x.markedPrice - if x.live then p.markedIn else p.markedOut)

def base (x : CutRow) (p : Offset) : Int :=
  x.a*p.inside + x.h*p.outside + x.q*p.markedIn + x.r*p.markedOut

def demand (x : CutRow) (p : Offset) (cost : Nat → Nat → Nat) (s : Nat) : Int :=
  if x.live then 0 else max 0 (4*((s : Int)-x.a-x.q) + x.q - cost x.d x.b - x.base p)

def supply (x : CutRow) (p : Offset) : Int :=
  x.h*x.bareAbove p + x.r*x.markedAbove p

/-- At the full double/triple boundary a two needs five triple contacts. -/
def tripleOffset : Offset := ⟨-2,4,0,0⟩

end CutRow
end Erdos151.GeneralLower.PaidDeletion.DirectBand
