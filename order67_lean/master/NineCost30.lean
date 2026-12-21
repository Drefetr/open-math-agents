import order67_lean.master.Fee30
import order67_lean.master.Mask22

/-! The two incidence prices distinguish witnesses with a vertex of
degree at least eleven from those of maximum degree ten. -/
namespace Erdos151.Order67.Master.Price30
open Reduction Exterior41 PathRank
open scoped Classical

def fee9 (big : Bool) (p j k : Nat) : Int :=
  if big then
    if p = 2 ∧ j = 2 then (if k = 0 then 9 else if k = 1 then 7 else 6)
    else if p = 3 ∧ j = 1 then (if k = 0 then 17 else 16)
    else if p = 3 ∧ j = 2 then (if k = 0 then 13 else if k = 1 then 14 else 12)
    else if p = 3 ∧ j = 3 then (if k = 0 then 9 else if k = 1 then 7 else if k = 2 then 6 else 4)
    else if p = 4 ∧ j = 4 then (if k = 0 then 10 else if k = 1 then 6 else if k = 2 then 2 else 0)
    else fee big p j
  else
    if p = 2 ∧ j = 2 then (if k = 0 then 11 else if k = 1 then 8 else 17)
    else if p = 3 ∧ j = 3 then (if k = 0 then 12 else if k = 3 then 3 else 8)
    else if p = 4 ∧ j = 4 then
      (if k = 0 then 22 else if k = 1 then 15 else if k = 2 then 20 else if k = 3 then 40 else 2)
    else fee big p j

noncomputable def part9 (big : Bool) (g : Group) (m t : Nat) (i : Fin g.rows.length) : Int :=
  if m.testBit i.val then 0 else
    let r := g.rows.get i
    fee9 big (bits g.rows.length r) (bits g.rows.length (r &&& m)) (bits g.rows.length (r &&& t))

noncomputable def cost (big : Bool) (g : Group) (m t : Nat) : Int :=
  ((List.finRange g.rows.length).map (part9 big g m t)).sum

def NineBound (big : Bool) (Q : Host) : Prop :=
  (big = false → ∀ v, degree Q v ≤ 10) →
  ∀ {x : V} {g : Group} {m t : Nat}, degree Q x = 9 → g ∈ book → m ∈ g.masks →
    ∀ c : Chart Q x g m, g.accept m = true → PriceSmall.valid g m = true →
      t &&& m = t → (∀ i, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i)) →
      cost big g m t ≤ if big then
        28 + (if ∃ i, 11 ≤ degree Q (c.f i) then (17 : Int) else 0)
        else 31 + 2*(bits g.rows.length t : Int)

end Erdos151.Order67.Master.Price30
