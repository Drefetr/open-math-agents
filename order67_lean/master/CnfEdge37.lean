import order67_lean.master.CnfPoint37

/-! Aggregate the linear terms in a row once before checking arcs. -/
namespace Erdos151.Order67.Master.Conflict37.Affine
open PurePrices LowerPrices Spend34.Sloped
set_option maxHeartbeats 1500000

structure Raw where
  s : Cell
  x : Nat
  y : Nat
  c : Nat
  h : Nat
  g : Nat

def price (s t : Raw) : Int :=
  let q := (t.s.base.b:Int)-t.s.base.t
  let r := if 6 ≤ t.s.base.b then q else 0
  let p := if 6 ≤ t.s.base.b then 0 else min (14-(s.s.base.b:Int)) q
  let l := if 6 ≤ t.s.base.b then 0 else hcap t.s.base.b t.s.base.d - q
  Spend34.Sloped.cost s.s t.s + ((s.x:Int)*q + (s.y:Int)*p + (s.c:Int)*l +
    (s.h:Int)*r + (s.g:Int)*(2*q+(if 6 ≤ t.s.base.b then 0 else 2*q)))

def priA (ls : List PrivateRate) : Int := (ls.map fun i => (i.price:Int)*(2*i.den)).sum
def priB (ls : List PrivateRate) : Int := (ls.map fun i => (i.price:Int)*i.num).sum
def slA (ls : List Rate) : Int := (ls.map fun i => (i.price:Int)*(2*i.v)).sum
def slB (ls : List Rate) : Int := (ls.map fun i => (i.price:Int)*(2*(i.u-i.v))).sum

private theorem ps (s t : Row) (ls : List PrivateRate) :
    (ls.map (fun i => (i.price : Int) * privateB s.index t.index i)).sum =
      priA ls * ((t.b:Int)-t.t) - priB ls * max 0 (14-(s.b:Int)-((t.b:Int)-t.t)) := by
  induction ls with
  | nil => simp [priA,priB]
  | cons i ls ih =>
    simp only [List.map_cons,List.sum_cons,priA,priB,privateB,Row.index] at ih ⊢
    grind

private theorem sl (t : Row) (ls : List Rate) (ht : t.t ≤ t.b) :
    (ls.map (edge t)).sum = -slA ls * ((t.d:Int)+t.b) -
      slB ls * (((t.b:Int)-t.t) + if 6 ≤ t.b then 0 else (t.d:Int)) := by
  induction ls with
  | nil => simp [slA,slB]
  | cons i ls ih =>
    simp only [List.map_cons,List.sum_cons,slA,slB,edge,Int.natCast_sub ht] at ih ⊢
    grind

structure Data where
  high : Bool
  w : Int
  d : Int
  q : Int
  cap : Int
  k : Int
  hp : Int
  lp : Int
  a : Int
  b : Int
  g : Int
  z : Int
  v : Int
  y : Int
  c : Int

def data (u : Raw) : Data :=
  let s := u.s.base
  let a := 2*(s.clip:Int) + priA s.priv + u.x - slB u.s.rates
  ⟨decide (6 ≤ s.b), (s.d:Int)+s.b, s.d, (s.b:Int)-s.t, hcap s.b s.d, 14-(s.b:Int),
    s.highRate, s.lowRate, -2*(s.root:Int)-slA u.s.rates, a+u.h+2*(u.g:Int), a+4*(u.g:Int)-u.c,
    priB s.priv, slB u.s.rates, u.y, u.c⟩

def arc (s t : Data) : Int :=
  s.a*t.w - s.z*max 0 (s.k-t.q) +
  if t.high then s.b*t.q - s.hp else
    s.g*t.q - s.lp - s.v*t.d + s.y*min s.k t.q + s.c*t.cap

theorem correct (s t : Raw) (ht : t.s.base.t ≤ t.s.base.b) :
    price s t = arc (data s) (data t) := by
  simp only [price,Spend34.Sloped.cost,PurePrices.charge,ps,sl _ _ ht,arc,data,decide_eq_true_eq]
  by_cases hi : 6 ≤ t.s.base.b
  · simp only [if_pos hi]
    grind
  · simp only [if_neg hi]
    grind

end Erdos151.Order67.Master.Conflict37.Affine
