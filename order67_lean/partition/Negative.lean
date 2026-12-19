import order67_lean.partition.Pilot

namespace Erdos151.Order67.Partition.Tests

def k : Key := ⟨37,30,22,22,22,1⟩
def other : Key := { k with j := 2 }
def a : Mask := 2^80
def b : Mask := 2^82
def ab : Mask := union a b
def p : Removal := ⟨⟨k,a⟩,Transfer.floor132⟩
def q : Removal := ⟨⟨k,b⟩,Transfer.mixed⟩
def row (cs : List Removal) (r : Mask := 0) : Row := ⟨⟨k,ab⟩,[⟨cs,r⟩],r⟩

example : live ab 80 ∧ ¬ live ab 81 ∧ live ab 82 := by decide +kernel
example : live (2^350) 350 := by decide +kernel
example : disjoint a b = true ∧ inter a b = 0 ∧ minus a b = a := by decide +kernel
example : (row [p,q]).check = true := by decide +kernel
example : (row [q,p]).check = true := by decide +kernel
example : (row [p] b).check = true := by decide +kernel

-- A duplicate bit, a zero cut, a different j, a missing last cut, an inserted hole,
-- an incorrect final residual and an incorrect saved intermediate residual.
example : (row [p,p,q]).check = false := by decide +kernel
example : (row [p,⟨⟨k,0⟩,q.label⟩,q]).check = false := by decide +kernel
example : (row [p,⟨⟨other,b⟩,q.label⟩]).check = false := by decide +kernel
example : (row [p]).check = false := by decide +kernel
example : (row [p,⟨⟨k,2^81⟩,p.label⟩,q]).check = false := by decide +kernel
example : (row [p] a).check = false := by decide +kernel
example : replay k ab [⟨[p],a⟩,⟨[q],0⟩] 0 = false := by decide +kernel

example : scan 0 (2^48) [row [p,q],row [p,q]] = false := by decide +kernel
example : checkBlock [row [p,q]] 0 (2^48) 2 4 = false := by decide +kernel
example : checkBlock [row [p,q]] 0 (2^48) 1 2 = true := by decide +kernel

-- Whole-mask replay still accepts this high bit. The count width must reject it.
def highRow : Row := ⟨⟨k,2^350⟩,[⟨[⟨⟨k,2^350⟩,p.label⟩],0⟩],0⟩
example : highRow.check = true ∧ scan 0 (2^48) [highRow] = false := by decide +kernel

-- The actual first Transfer key is missing 92 between two live values.
example : live 649029679676617741284662646407168 91 ∧
    ¬ live 649029679676617741284662646407168 92 ∧
    live 649029679676617741284662646407168 93 := by decide +kernel

-- Replay does not authorize a name. A realization at 80 defeats this obligation.
def relabel : Removal := { p with label := ⟨"","Unproved"⟩ }
example : (row [relabel,q]).check = true ∧ relabel.item.mask = p.item.mask ∧
    relabel.label ≠ p.label := by decide +kernel
example : ¬ Obligation [row [relabel,q]] (fun (_ : Unit) _ x => x = 80) relabel.label := by
  intro h
  exact h relabel (List.mem_cons_self ..) rfl 80 (by decide +kernel) () rfl

end Erdos151.Order67.Partition.Tests
