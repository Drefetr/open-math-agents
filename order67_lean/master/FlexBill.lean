import order67_lean.master.SlopeBill34

/-! Linear charges in the marked link surplus. The two endpoint checks cover
all possible link sizes with the same marked and bare degrees. -/
namespace Erdos151.Order67.Master

def strictCost (j : Int) : Int :=
  if j ≤ 9 then 0 else if j = 10 then 73 else if j = 11 then 204 else if j = 12 then 1400 else 2596

namespace Spend34.Sloped.Flex
open Reduction Exterior41 LowerPrices Lower33 PurePrices

structure Line where
  cell : Cell
  tilt : Int

def lo (s : Row) : Int :=
  let j := (s.d:Int)-s.b
  if 6 ≤ s.b then 0 else max j 10 - j

def hi (s : Row) : Int :=
  let j := (s.d:Int)-s.b
  if 6 ≤ s.b then 0 else (j-1)*(j-1)/4+1-j

def endpoint (s : Row) (a : Int) : Int := max (a*lo s) (a*hi s)

def boost (s : Line) : Int :=
  (if s.cell.base.t < s.cell.base.b then (s.cell.base.root:Int) else 0) +
  (s.cell.rates.map (fun i => (i.price:Int)*i.u)).sum

def extra (s : Row) (q z : Nat) (g : Int) : Int :=
  g*((s.d:Int)+s.b) + (if 6 ≤ s.b then 0 else
    (q:Int)*(5-(s.b:Int)) - (z:Int)*strictCost ((s.d:Int)-s.b))

def coeff (s : Line) (m : Int) : Int := 2*(m + (s.cell.base.t:Int)*s.tilt)

def check (P : Prices) (q : Nat) (m : Int) (z : Nat) (g e w u : Int) (s : Line) : Bool :=
  let r := s.cell.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.cell.rates.all fun i => decide (Sloped.allowed r i)) &&
  decide (2*(term P r + extra r q z g + Spend34.value false w r +
      (s.cell.rates.map (Sloped.vertex e w r)).sum) + boost s*u + endpoint r (coeff s m) ≤ 0)

def side (s t : Line) : Int :=
  2*cost s.cell t.cell + endpoint s.cell.base (-(if 6 ≤ t.cell.base.b then 2*s.tilt else 0) - boost t)

def valid (P : Prices) (lines : List Line) (q : Nat) (m : Int) (z : Nat) (g e w l u : Int) : Bool :=
  decide (0 < 33*P.a + 34*P.h + P.m*(264+e) + (P.w:Int)*w + g*w + (q:Int)*e -
      (z:Int)*((if e=18 then 2352 else 6400) - 312*l) +
      min (m*((264+e)/2 + 3*l)) (m*((264+e)/2 + 3*u))) &&
  (lines.map (fun s => s.cell.base.tag) == tags) &&
  lines.all (check P q m z g e w u) &&
  lines.all (fun s => lines.all (fun t => decide (side s t + side t s ≤ 0)))

def Accepts (e w l u : Int) : Prop := ∃ P lines q m z g, valid P lines q m z g e w l u = true

end Spend34.Sloped.Flex
end Erdos151.Order67.Master
