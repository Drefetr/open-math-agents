import order67_lean.master.CnfPoint38

/-! The conflict price depends on two class counts and on the
number of uncovered outsiders. Each option is tested locally. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Conflict
open Reduction Exterior41 LowerPrices PurePrices Conflict37
open scoped Classical

structure Rate where
  pin : Nat
  port : Nat
  conflict : Nat
  fill : Int
  dom : Nat
  busy : Nat

def localPrice (r : Rate) (b t z i j : Nat) (lim : Int) : Int :=
  (r.pin:Int)*(2*(z:Int)+i+j) - (r.port:Int)*j +
    (r.conflict:Int)*(lim - (Conflict37.demand b t z i j:Int))

def options (n : Nat) (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  if r.pin = 0 ∧ (r.conflict:Int)*lim ≤ r.fill then true else
  (List.range (if b = 11 then 9 else 4)).all fun z =>
    (List.range ((14-b)*t+1)).all fun i =>
      (List.range ((14-b)*(b-t)+1)).all fun j =>
        decide (Spend38.Units n b t z i j → localPrice r b t z i j lim ≤ r.fill)

def allowedRate (n : Nat) (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  (if b = 11 ∨ b = 12 then options n r b t lim
    else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0)) &&
  decide (r.dom = 0 ∨ 6 ≤ b) && decide (r.busy = 0 ∨ b = 12)

def bonus (n : Nat) (r : Rate) (b t : Nat) : Int :=
  let p := ((b-t:Nat):Int)
  r.fill - (r.pin:Int)*(2*((n:Int)-p)) +
    (r.dom:Int)*(p*(27-2*(b:Int)+p)/2 - ((n:Int)-p)) +
    (r.busy:Int)*(2*((t:Int)+max ((t:Int)+4) (min 7 (t:Int)+6))-4*((n:Int)-12+(t:Int)))

def transfer (r : Rate) (b d u q : Nat) : Int :=
  let s := (d:Int)-u
  let h := if 6 ≤ d then s else 0
  let p := if 6 ≤ d then 0 else min (14-(b:Int)) s
  let l := if 6 ≤ d then 0 else hcap d q - s
  (r.pin:Int)*s + (r.port:Int)*p + (r.conflict:Int)*l +
    (r.dom:Int)*h + (r.busy:Int)*(2*s+(if 6 ≤ d then 0 else 2*s))

structure Line where
  c : Cell
  r : Rate

def base (s : Line) := s.c.base

def entry (n m : Nat) (P : Prices) (q z β : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (6 ≤ r.b → β ≤ r.root) &&
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  allowedRate n s.r r.b r.t lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value m 1 1 w r + (s.c.rates.map (vertex n e w r)).sum + bonus n s.r r.b r.t ≤ 0)

def arc (s t : Line) : Int :=
  cost s.c t.c + transfer s.r s.c.base.b t.c.base.b t.c.base.t t.c.base.d

def valid (n m : Nat) (P : Prices) (ls : List Line) (q z β : Nat) (g : Int) (e ehi lo w d lim target : Int) : Bool :=
  decide (0 < (n:Int)*P.a + (m:Int)*P.h + min (P.m*(8*(n:Int)+e)) (P.m*(8*(n:Int)+ehi)) +
    min (((P.w:Int)+g)*lo + (m:Int)*((β:Int)*(w-lo))) (((P.w:Int)+g)*w) + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (entry n m P q z β g e w lim) &&
  ls.all (fun s => ls.all (fun t => decide (arc s t + arc t s ≤ 0)))

def Accepts (n m : Nat) (e ehi lo w d lim target : Int) : Prop :=
  ∃ P ls q z β g, valid n m P ls q z β g e ehi lo w d lim target = true

theorem lookup {r : Rate} {n b t z i j : Nat} {lim : Int} (ok : options n r b t lim = true)
    (row : Spend38.Units n b t z i j) : localPrice r b t z i j lim ≤ r.fill := by
  unfold options at ok
  split at ok
  · next low =>
    have pay := Int.mul_le_mul_of_nonneg_left
      (show lim - (Conflict37.demand b t z i j:Int) ≤ lim by omega) (Int.natCast_nonneg r.conflict)
    have neg := Int.mul_nonneg (Int.natCast_nonneg r.port) (Int.natCast_nonneg j)
    simp only [localPrice,low.1,Int.natCast_zero,Int.zero_mul]
    omega
  have := row.1
  have := row.2.1
  have := row.2.2.1
  apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok z
    (List.mem_range.mpr (by split_ifs at * <;> omega))) i (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega)))
  exact row

end Erdos151.Order67.Master.Spend38.Sloped.Conflict
