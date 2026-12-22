import Order67DegreeSixArchiveArgument

/-! Exact menus for the degree-six archive case `a9d496fc`. -/
namespace Erdos151.Order67

open Finset

/-- A four-cycle alongside a rooted component with three path centers. -/
def zeroMarkH6ArchiveAllCycle : DegreeSixLabel where
  mask x := #[8256, 8256, 8320, 8320, 8448, 8448, 3, 12, 48, 3072, 4608, 4608, 3072, 63][x.val]?.getD 0
  spokes x := if x = 13 then 4 else 7

def allCyclePath (i : Fin 3) : Fin 14 := ⟨6 + i.val, by omega⟩
def allCycleOld : Finset (Fin 14) := {0, 1, 2, 3, 4, 5}
def allCycleSide (s : Bool) : Finset (Fin 14) := if s then {9, 12} else {10, 11}
def allCycleCenter (s : Bool) : Fin 14 := if s then 9 else 10
def allCycleTwin (s : Bool) : Fin 14 := if s then 12 else 11
def allCycleS (s : Bool) : Finset (Fin 14) := {6, 7, 8, 13} ∪ allCycleSide s
def allCycleT (s : Bool) : Finset (Fin 14) := allCycleOld ∪ allCycleSide s
def allCycleThin (p : Fin 3) (s : Bool) : Finset (Fin 14) :=
  zeroMarkH6ArchiveAllCycle.neighbors (allCyclePath p) ∪
    (({6, 7, 8} : Finset (Fin 14)).erase (allCyclePath p)) ∪ allCycleSide s

theorem all_cycle_caps : ∀ i, zeroMarkH6ArchiveAllCycle.grade i ≤ 10 ∧
    zeroMarkH6ArchiveAllCycle.spokes i ≤ 8 ∧
    zeroMarkH6ArchiveAllCycle.grade i ≤ 8 + (8 - zeroMarkH6ArchiveAllCycle.spokes i) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem all_cycle_path_zero_menu {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveAllCycle (allCyclePath 0) m S) :
    ∃ s : Bool, (m = 3 ∧ S = allCycleT s) ∨ (m = 2 ∧ S = allCycleThin 0 s) :=
  degreeSixMenuCheck_sound (accept := fun m S => ∃ s : Bool,
    (m = 3 ∧ S = allCycleT s) ∨ (m = 2 ∧ S = allCycleThin 0 s)) (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem all_cycle_path_one_menu {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveAllCycle (allCyclePath 1) m S) :
    ∃ s : Bool, (m = 3 ∧ S = allCycleT s) ∨ (m = 2 ∧ S = allCycleThin 1 s) :=
  degreeSixMenuCheck_sound (accept := fun m S => ∃ s : Bool,
    (m = 3 ∧ S = allCycleT s) ∨ (m = 2 ∧ S = allCycleThin 1 s)) (by decide +kernel) h

def allCycleCenterMenu (s : Bool) (m : Nat) (S : Finset (Fin 14)) : Prop :=
  (m = 2 ∧ S = allCycleS (!s)) ∨ (m = 3 ∧ S = allCycleT (!s)) ∨
    (∃ p : Fin 3, m = 2 ∧ S = allCycleThin p (!s))

instance (s : Bool) : DecidableRel (allCycleCenterMenu s) := fun m S => by
  unfold allCycleCenterMenu
  infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem all_cycle_center_menu (s : Bool) {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveAllCycle (allCycleCenter s) m S) : allCycleCenterMenu s m S := by
  cases s
  · exact degreeSixMenuCheck_sound (accept := allCycleCenterMenu false) (by decide +kernel) h
  · exact degreeSixMenuCheck_sound (accept := allCycleCenterMenu true) (by decide +kernel) h

end Erdos151.Order67
