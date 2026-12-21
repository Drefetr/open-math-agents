import order67_lean.master.Five36Bill
import order67_lean.master.SmallGeometry35

/-! Width prices on the support of the entire marked graph.
The vertex type separates the inactive low from the active lows
and identifies mixed high neighbours at each end of a bare edge. -/
namespace Erdos151.Order67.Master.Wide36
open Reduction Exterior41 LowerPrices Lower33
open Five36 (Prices Row)
open Five36.Sloped (Cell Rate shift)

def index (s : Row) : Key :=
  ⟨s.b,s.t,decide (s.b+8 ≤ s.d),s.d == s.b⟩

def term (p : Prices) (δ : Int) (s : Row) : Int :=
  (if 6 ≤ s.b then (if s.d = s.b then p.h else p.mx)
   else if s.b+8 ≤ s.d then p.a else p.a+δ) +
  (p.m:Int)*(if s.b+8 ≤ s.d then (s.d : Int)-s.b else 0) +
  (p.w : Int)*((s.d : Int)+s.b)

def tags : List (Nat × Nat × Nat) :=
  (List.range 14).flatMap fun b =>
  (List.range (b+1)).flatMap fun t =>
    if b ≤ 5 then (List.range (14-max 6 (b+5))).map fun i => (b,t,max 6 (b+5)+i)
    else if b ≤ 8 then (b,t,b) :: ((List.range (9-b)).map fun i => (b,t,b+5+i))
    else if 11 ≤ b ∧ 17 + t < 2*b then [] else [(b,t,b)]

def fee (ia d r : Nat) : Int :=
  if r ≤ ia then min (minimum12 d 0) (minimum12 d 1) else minimum12 d 0

def value (ia m : Nat) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (u - fee ia s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * (35-(s.t:Int)) - PurePrices.floor s.b s.t) +
  (s.single:Int)*m +
  (s.priv.map (fun i => (i.price : Int) * privateV 36 (index s) i)).sum

def charge (s t : Row) : Int :=
  -(if 6 ≤ t.b then s.highRate else s.lowRate) +
  (s.root : Int) * (-(2 * ((t.d : Int)+t.b))) +
  (s.clip : Int) * (2 * ((t.b:Int) - t.t)) -
  (if 6 ≤ t.b ∧ t.d ≠ t.b then (s.single : Int) else 0) +
  (s.priv.map (fun i => (i.price : Int) * privateB (index s) (index t) i)).sum

def checkRow (ia m : Nat) (p : Prices) (δ u : Int) (s : Row) : Bool :=
  decide (s.root = 0 ∨ 6 ≤ s.b ∧ s.b = s.d) &&
  decide (s.clip = 0 ∨ 11 ≤ s.b ∧ s.b ≤ 13) &&
  s.priv.all (allowed (index s)) &&
  decide (term p δ s + value ia m u s ≤ 0)

open Spend34 (supports)
def allowed (ia : Nat) (s : Row) (i : Rate) : Prop :=
  6 ≤ s.b ∧ s.d = s.b ∧ s.t + ia < s.b ∧ i.v ≤ i.u ∧ 0 ≤ i.v ∧
    supports (66-s.d) i.u i.a ∧ supports (66-s.d) i.v i.b

instance (ia : Nat) (s : Row) (i : Rate) : Decidable (allowed ia s i) := by unfold allowed; infer_instance

def vertex (ia m : Nat) (w : Int) (s : Row) (i : Rate) : Int :=
  let a := 31+(m:Int)-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*(528+21*m-ia)-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def edge (t : Row) (i : Rate) : Int :=
  (i.price:Int) * (-(2*i.v*((t.d:Int)+t.b)) -
    2*(i.u-i.v)*(((t.b-t.t:Nat):Int) + if t.d = t.b then 0 else (t.d:Int)) +
    (if 6 ≤ t.b ∧ t.d ≠ t.b then 2*(i.a-i.b) else 0))

def cost (s t : Cell) : Int := charge s.base t.base + (s.rates.map (edge t.base)).sum

def checkOne (ia m : Nat) (p : Prices) (δ w : Int) (s : Cell) : Bool :=
  (s.rates.all fun i => decide (allowed ia s.base i)) &&
    checkRow ia m (shift p (s.rates.map (vertex ia m w s.base)).sum) δ w s.base

def tilt (P : Prices) (k w : Int) : Prices := {P with h := P.h + k*w}

def pos (ia m : Nat) (P : Prices) (δ k w : Int) : Int :=
  31*P.a + (ia:Int)*δ + (36-(m:Int))*(P.h+k*w) + (m:Int)*P.mx +
    (P.m:Int) * (8*(31-(ia:Int))+30) + (P.w:Int)*w

def cellsOk (ia m : Nat) (P : Prices) (δ k l u : Int) (cells : List Cell) : Bool :=
  decide (0 < pos ia m P δ k l ∧ 0 < pos ia m P δ k u) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne ia m (tilt P k l) δ l) &&
  cells.all (checkOne ia m (tilt P k u) δ u)

def pairOk (a b : List Cell) : Bool :=
  a.all (fun s => b.all (fun t => decide (cost s t + cost t s ≤ 0)))

theorem pair_append {a b : List Cell} (aa : pairOk a a = true)
    (ab : pairOk a b = true) (bb : pairOk b b = true) :
    pairOk (a ++ b) (a ++ b) = true := by
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq,List.mem_append] at *
  rintro i (ia|ib) j (ja|jb)
  · exact aa _ ia _ ja
  · exact ab _ ia _ jb
  · rw [Int.add_comm]
    exact ab _ ja _ ib
  exact bb _ ib _ jb

def Band (ia m : Nat) (l u : Int) : Prop :=
  ∃ (P : Prices) (δ k : Int) (cells : List Cell),
    cellsOk ia m P δ k l u cells = true ∧ pairOk cells cells = true

end Erdos151.Order67.Master.Wide36
