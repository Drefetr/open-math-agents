import order67_lean.master.CnfPrice37
import order67_lean.master.SlotCharge37

/-! The conflict price depends on two class counts and on the
number of uncovered outsiders. Each option is tested locally. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Slots
open Reduction Exterior41 LowerPrices PurePrices Conflict37
open scoped Classical


open PureSide.Loose
abbrev Rate := Conflict.Rate
abbrev Line := Conflict.Line
abbrev bonus := Conflict.bonus
abbrev transfer := Conflict.transfer
abbrev arc := Conflict.arc

def more (b t z i j : Nat) : Prop :=
  b = 12 → (z = 3 → j + 6 ≤ 2*(b-t)) ∧ (z = 2 → j + 2 ≤ 2*(b-t)) ∧
    (z = 1 → j + 1 ≤ 2*(b-t)) ∧ (z ≠ 0 → i-t+z ≤ 12)

instance (b t z i j : Nat) : Decidable (more b t z i j) := by unfold more; infer_instance

def localPrice (u v : Nat) (r : Rate) (b t z i j : Nat) (lim : Int) : Int :=
  Conflict.localPrice r b t z i j lim -
    (u:Int)*need 11 b t z i - (v:Int)*need 12 b t z i

def options (u v : Nat) (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  (List.range (if b = 11 then 9 else 4)).all fun z =>
    (List.range ((14-b)*t+1)).all fun i =>
      (List.range ((14-b)*(b-t)+1)).all fun j =>
        decide (Units b t z i j → more b t z i j → localPrice u v r b t z i j lim ≤ r.fill)

def allowedRate (u v : Nat) (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  (if b = 11 ∨ b = 12 then options u v r b t lim
    else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0)) &&
  decide (r.dom = 0 ∨ 6 ≤ b) && decide (r.busy = 0)


def income (u v b t : Nat) : Int :=
  if 6 ≤ b then 0 else (u:Int)*supply 11 t + (v:Int)*supply 12 t

def entry (P : Prices) (q z u v : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  allowedRate u v s.r r.b r.t lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value 1 1 w r + (s.c.rates.map (vertex e w r)).sum + bonus s.r r.b r.t + income u v r.b r.t ≤ 0)

def valid (P : Prices) (ls : List Line) (q z u v : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + ((P.w:Int)+g)*w + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (entry P q z u v g (2*d-e) w lim) &&
  ls.all (fun s => ls.all (fun t => decide (arc s t + arc t s ≤ 0)))

def Accepts (e w d lim target : Int) : Prop :=
  ∃ P ls q z u v g, valid P ls q z u v g e w d lim target = true

theorem lookup {u v : Nat} {r : Rate} {b t z i j : Nat} {lim : Int} (ok : options u v r b t lim = true)
    (row : Units b t z i j) (extra : more b t z i j) : localPrice u v r b t z i j lim ≤ r.fill := by
  have := row.1
  have := row.2.1
  have := row.2.2.1
  apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok z
    (List.mem_range.mpr (by split_ifs at * <;> omega))) i (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega)))
  · exact row
  exact extra

end Erdos151.Order67.Master.Spend37.Sloped.Slots
