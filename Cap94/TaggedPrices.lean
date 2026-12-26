import Init

/-!
# Certificates for three rounds of tagged deficiency

A layer with coefficients (p,b,c,t) and intercept Z asserts
    Z + b |Y| ≤ p e + c L + t R
for tagged subset Y. The total tagged degree L counts an internal
edge twice. R counts only those two internal incidences.

The multiplier r blends a child certificate with a known child
edge floor. The multiplier w reserves a part of the parent floor.
The free parameter h uses the equality between the tagged degree
sum and all degrees into the tags.
-/
namespace Erdos151.GeneralLower.PaidDeletion.Tagged

structure Rate where
  p : Int
  b : Int
  c : Int
  t : Int

structure Row where
  z : Int
  r : Int
  h : Int
  w : Int

structure Layer where
  rate : Rate
  lo : Nat
  rows : List Row

def Layer.get (l : Layer) (m : Nat) : Row :=
  l.rows[m-l.lo]?.getD ⟨0,0,0,0⟩

def zero : Layer := ⟨⟨0,0,0,0⟩,0,[]⟩

structure Certificate where
  root : Layer
  middle : Layer
  bottom : Layer

abbrev Seed := Nat → Nat → Int

def balance (x y : Rate) (o : Row) (m d a i k : Int) : Int :=
  2*(o.r*d*d+k+y.c*d*a) - (m*o.r-x.p+o.w)*d - 2*o.h*a +
  i*(2*(y.b*(m-1-d)+y.c*d*(d-m)+y.t*a*(2*d-m) -
    x.b + (x.c+o.h)*d+x.t*a))

def blended (f : Seed) (l : Layer) (r : Int) (C m : Nat) : Int :=
  (l.get m).z + (r-l.rate.p)*f C m

def test (f : Seed) (C m : Nat) (l b : Layer) : Bool :=
  let o := l.get m
  decide (l.lo ≤ m ∧ m < l.lo + l.rows.length ∧ 0 < m ∧
    b.rate.p ≤ o.r ∧ 0 ≤ o.w) &&
  (List.range (C+1)).all fun d =>
    let k := blended f b o.r (C-1) (m-d-1)
    let atEnd := fun (i a : Int) =>
      decide (2*(o.z-o.w*f C m) ≤ (m : Int)*balance l.rate b.rate o m d a i k)
    atEnd 0 0 && atEnd 0 d && atEnd 1 0 && atEnd 1 d

def middleTest (f : Seed) (m : Nat) (v : Certificate) : Bool :=
  (List.range 16).all fun d => test f 14 (m-d-1) v.middle v.bottom

def bottomTest (f : Seed) (m : Nat) (v : Certificate) : Bool :=
  (List.range 30).all fun d => test f 13 (m-d-2) v.bottom zero

def valid (f : Seed) (m : Nat) (v : Certificate) : Bool :=
  test f 15 m v.root v.middle && middleTest f m v && bottomTest f m v

end Erdos151.GeneralLower.PaidDeletion.Tagged
