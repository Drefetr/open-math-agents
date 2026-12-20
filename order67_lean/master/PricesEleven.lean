import Init

/-! Integer price validation on the two classes of a set of eleven.
The coefficient of the mixed link count is nonnegative in each class,
so only its largest admissible value needs testing. -/
namespace Erdos151.Order67.Master.ElevenLP

structure Rates where
  u : Int
  v : Int
  mix : Int
  llh : Int
  hhl : Int
  cap : Nat
  llL : Nat
  llH : Nat
  hhL : Nat
  hhH : Nat
  lhL : Nat
  lhH : Nat

def scale : Int := 1000000

def light (p : Rates) (f t l h a b c : Int) : Int :=
  p.u + p.mix*h + p.llh*c - p.hhl*(2*b) - (p.cap:Int)*l -
    (p.llL:Int)*((l-f)*l-2*a+l*l) - (p.llH:Int)*((h-t)*l-c+l*h) -
    (p.lhL:Int)*((l-f)*h-c) - (p.lhH:Int)*(h*h)

def heavy (p : Rates) (f t l h a b c : Int) : Int :=
  p.v - p.mix*l - p.llh*(2*a) + p.hhl*c -
    (p.hhL:Int)*((l-f)*h-c+h*l) - (p.hhH:Int)*((h-t)*h-2*b+h*h) -
    (p.lhL:Int)*(l*l) - (p.lhH:Int)*((h-t)*l-c)

def score (p : Rates) (f t d l h a b c : Int) : Int :=
  if d = 8 then light p f t l h a b c else heavy p f t l h a b c

def base (d l h : Int) : Int :=
  let k := l+h
  let j := k*k/4
  if d = 8 then
    min (if 6 ≤ k then 2*k-4 else j) (min j ((k-5)*(k-5)+14-2*l))
  else if d = 9 then min j ((k-6)*(k-6)+18-2*l)
  else j

def roof (d l h a b : Int) : Int :=
  let m := min (l*h) (base d l h-a-b)
  if d = 8 then
    min (4*h-2*b) (if h = 2 then min m (if 0 < b then l else l+2) else m)
  else m

def test (p : Rates) (f t : Nat) (free : Bool) : Bool :=
  (List.range 3).all fun r =>
    let d : Int := 8 + (r:Int)
    (List.range (if r = 0 then f else f+1)).all fun i =>
    (List.range (if r = 0 then t+1 else t)).all fun j =>
      let l : Int := i
      let h : Int := j
      decide (d < l+h) ||
      (List.range ((if r = 0 then (if free then 0 else min (i*i/4) (i/2)) else i*i/4)+1)).all fun u =>
      (List.range (j*j/4+1)).all fun w =>
        let c := roof d l h u w
        decide (c < 0 ∨ score p f t d l h u w c ≤ scale*(2*d-8-l-h))

structure Valid (p : Rates) (f t : Nat) (free : Bool) (limit : Int) : Prop where
  upL : 0 ≤ p.llh + (p.llH:Int) + p.lhL
  upH : 0 ≤ p.hhl + (p.hhL:Int) + p.lhH
  pos : scale*22 < (f:Int)*p.u + (t:Int)*p.v - (p.cap:Int)*limit
  check : test p f t free = true

end Erdos151.Order67.Master.ElevenLP
