import order67_lean.partition.Accounting
import order67_lean.partition.Advance
import order67_lean.partition.H35
import order67_lean.partition.H36
import order67_lean.partition.Stages38
import order67_lean.partition.Final39
import order67_lean.partition.H40

namespace Erdos151.Order67.Partition

/-- The last H38 ledger and both late H39 ledgers can be consumed separately. -/
theorem H38.spanning_closed : Closed H38.spanning :=
  H38.verified.advanceBlock.advanceBlock.advanceBlock.toClosed

theorem H39.through125_closed : Closed H39.through125 :=
  H39.verified.advanceBlock.toClosed

theorem H39.through126_closed : Closed H39.through126 :=
  H39.verified.advanceBlock.advanceBlock.toClosed

namespace Round17

noncomputable def table : Table :=
  ((H35.table ++ H36.table) ++ H37.table) ++ ((H38.table ++ H39.table) ++ H40.table)

theorem verified : Block table 38482906972160 45079976738816 9792 89777 :=
  ((H35.verified.append H36.verified).append H37.verified).append
    ((H38.verified.append H39.verified).append H40.verified)

theorem enumerates :
    (points table).Nodup ∧ (points table).length = 89777 ∧
    ∀ k x, (k,x) ∈ points table ↔ Contains (inputs table) k x :=
  verified.enumerates

theorem once {k : Key} {x : Nat} (h : Contains (inputs table) k x) :
    (removals table).countP (assigned k x) = 1 :=
  verified.toClosed.once h

/-- Assemble independently proved slice obligations for a single realization relation. -/
theorem exclude {G : Type} {eligible : G → Prop} {realizes : G → Key → Nat → Prop}
    (bridge : Bridge table eligible realizes)
    (h35 : Sound H35.table realizes) (h36 : Sound H36.table realizes)
    (h37 : Sound H37.table realizes) (h38 : Sound H38.table realizes)
    (h39 : Sound H39.table realizes) (h40 : Sound H40.table realizes) :
    ∀ g, ¬ eligible g :=
  verified.toClosed.exclude bridge
    (((h35.append h36).append h37).append ((h38.append h39).append h40))

end Round17
end Erdos151.Order67.Partition
