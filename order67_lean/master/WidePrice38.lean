import order67_lean.master.WideCut38
import order67_lean.master.CnfPrice38

/-! Pointwise prices for the final two small excesses. The same
occupancy prices are charged to centres and credited to low vertices. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices PurePrices Conflict37
open scoped Classical
open PureSide.Wide

structure Rate where
  pin : Nat
  port : Nat
  conflict : Nat
  fill : Int
  dom : Nat
  g : Nat
  q : Nat

structure Line where
  c : Cell
  r : Rate

abbrev more := Spend37.Sloped.WideSlots.more

def bonus (n : Nat) (r : Rate) (b t : Nat) : Int :=
  let p := ((b-t:Nat):Int)
  r.fill - (r.pin:Int)*(2*((n:Int)-p)) +
    (r.dom:Int)*(p*(27-2*(b:Int)+p)/2 - ((n:Int)-p))

def transfer (r : Rate) (b d u q : Nat) : Int :=
  let s := (d:Int)-u
  let h := if 6 ≤ d then s else 0
  let p := if 6 ≤ d then 0 else min (14-(b:Int)) s
  let l := if 6 ≤ d then 0 else hcap d q - 1 - s
  (r.pin:Int)*s + (r.port:Int)*p + (r.conflict:Int)*l + (r.dom:Int)*h +
    (r.g:Int)*((if 6 ≤ d then 24 else 18+(13-(q:Int)))-(d:Int)-q) +
    (r.q:Int)*(if 6 ≤ d then 0 else -((12-(hcap d q-1)+s)/4))

def arc (s t : Line) : Int :=
  cost s.c t.c + transfer s.r s.c.base.b t.c.base.b t.c.base.t t.c.base.d

def localPrice (n u v o : Nat) (r : Rate) (b t z i j : Nat) (e w lim : Int) : Int :=
  (r.pin:Int)*(2*(z:Int)+i+j) - (r.port:Int)*j +
    (r.conflict:Int)*(lim - (demand b t z i j:Int)) -
    (u:Int)*need 11 b t z i j - (v:Int)*need 12 b t z i j - (o:Int)*need 10 b t z i j -
    (r.g:Int)*cutG n b t z i j e w - (r.q:Int)*cutQ b t z i j lim

def options (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int) : Bool :=
  decide (r.pin = 0 ∧ r.g = 0 ∧ r.q = 0 ∧ (r.conflict:Int)*lim ≤ r.fill) ||
  (List.range (if b = 11 then 9 else 4)).all fun z =>
    (List.range ((14-b)*t+1)).all fun i =>
      (List.range ((14-b)*(b-t)+1)).all fun j =>
        decide (Spend38.Units n b t z i j → more b t z i j → localPrice n u v o r b t z i j e w lim ≤ r.fill)

def allowedRate (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int) : Bool :=
  (if b = 11 ∨ b = 12 then options n u v o r b t e w lim
    else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0 ∧ r.g = 0 ∧ r.q = 0)) &&
  decide (r.dom = 0 ∨ 6 ≤ b) && decide (r.g = 0 ∨ t < b)

def income (u v o b t d : Nat) : Int :=
  if 6 ≤ b then 0 else (u:Int)*supply 11 t d + (v:Int)*supply 12 t d + (o:Int)*supply 10 t d

def entry (n m : Nat) (P : Prices) (q z u v o : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  allowedRate n u v o s.r r.b r.t e w lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value m 1 1 w r + (s.c.rates.map (vertex n e w r)).sum +
    bonus n s.r r.b r.t + income u v o r.b r.t r.d ≤ 0)

def valid (n m : Nat) (P : Prices) (ls : List Line) (q z u v o : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < (n:Int)*P.a + (m:Int)*P.h + P.m*(8*(n:Int)+e) + ((P.w:Int)+g)*w +
    (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (entry n m P q z u v o g e w lim) &&
  ls.all (fun s => ls.all (fun t => decide (arc s t + arc t s ≤ 0)))

def Accepts (n m : Nat) (e w d lim target : Int) : Prop :=
  ∃ P ls q z u v o g, valid n m P ls q z u v o g e w d lim target = true

theorem lookup {n u v o : Nat} {r : Rate} {b t z i j : Nat} {e w lim : Int}
    (ok : options n u v o r b t e w lim = true) (row : Spend38.Units n b t z i j)
    (extra : more b t z i j) : localPrice n u v o r b t z i j e w lim ≤ r.fill := by
  rw [options,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with fast|ok
  · unfold localPrice
    simp only [fast.1,fast.2.1,fast.2.2.1,Int.natCast_zero,Int.zero_mul,Int.mul_sub]
    have := Int.mul_nonneg (Int.natCast_nonneg r.port) (Int.natCast_nonneg j)
    have := Int.mul_nonneg (Int.natCast_nonneg r.conflict) (Int.natCast_nonneg (demand b t z i j))
    have := Int.mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg (need 11 b t z i j))
    have := Int.mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (need 12 b t z i j))
    have := Int.mul_nonneg (Int.natCast_nonneg o) (Int.natCast_nonneg (need 10 b t z i j))
    omega
  have := row.1
  have := row.2.1
  have := row.2.2.1
  apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok z
    (List.mem_range.mpr (by split_ifs at * <;> omega))) i (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega)))
  · exact row
  exact extra

end Erdos151.Order67.Master.Spend38.Sloped.Wide
