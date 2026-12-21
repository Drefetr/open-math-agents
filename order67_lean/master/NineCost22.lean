import order67_lean.master.Heavy22

/-! A mixed edge at a nine having just one common large neighbour
receives a four-unit rebate if its three common neighbours are heavy. -/
namespace Erdos151.Order67.Master.Price22
open PathRank

def fee9 (p j k : Nat) : Int :=
  if p = 3 ∧ j = 3 ∧ k = 1 then 36 else fee p j

noncomputable def part9 (g : Group) (m t : Nat) (i : Fin g.rows.length) : Int :=
  if m.testBit i.val then 0 else
    let r := g.rows.get i
    fee9 (bits g.rows.length r) (bits g.rows.length (r &&& m)) (bits g.rows.length (r &&& t))

noncomputable def cost (g : Group) (m t : Nat) : Int :=
  ((List.finRange g.rows.length).map (part9 g m t)).sum

end Erdos151.Order67.Master.Price22
