import order67_lean.failure65.Profiles
import order67_lean.failure65.Scan
import order67_lean.failure65.Last

/-! The outstanding local graph obligation concerns just the degree-eight
and degree-nine stars. The kernel checks that the extracted rows imply the
coarser lookup tables and the three reverse-incidence restrictions. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- An offer refers to the same u for all three coordinates and the
common-X count. A listed row may overestimate the collection of offers. -/
structure Fits (K : Host) (X : Set67) (v : V) (r : Nat) : Prop where
  value : profile K X v = ((r / 16 : Nat) : Int)
  offers : ∀ u, free K X u → K.adj v u →
    (tripleTag K X v u = tag true 3 1 → common K X v u ≠ 0 → r.testBit 0 = true) ∧
    (tripleTag K X v u = tag true 2 0 → common K X v u ≠ 0 → r.testBit 1 = true) ∧
    (tripleTag K X v u = tag false 3 1 → common K X v u = 0 → r.testBit 2 = true) ∧
    (tripleTag K X v u = tag false 2 0 → common K X v u = 0 → r.testBit 3 = true)

/-- It suffices to cover roots in the eleven-position residual only.
Members of X are never light, whatever their actual degrees. -/
def StarCoverage : Prop :=
  ∀ (K : Host) (X : Set67), Small K X → Closed K X → count (free K X) = 11 →
    ∀ v, free K X v →
      (degree K v = 8 → ∃ r ∈ profiles8, Fits K X v r) ∧
      (degree K v = 9 → ∃ r ∈ profiles9, Fits K X v r)

def valid8 (r : Nat) : Bool :=
  possible8 (r/16) && (!(r/16 == sig 4477199927680392 505 4) ||
    !(r.testBit 2 && r.testBit 3))

def valid9 (r : Nat) : Bool :=
  possible9 (r/16) && (!(r/16 == sig 4477199927680392 505 1) || !r.testBit 0) &&
    (!(r/16 == sig 4477199927680392 505 9) || !r.testBit 1)

theorem eight_table : profiles8.all valid8 = true := by decide +kernel
theorem nine_table : profiles9.all valid9 = true := by decide +kernel

variable {K : Host} {X : Set67}

theorem reverse_of_stars (book : StarCoverage) (m : Small K X) (s : Closed K X)
    (n : count (free K X) = 11) : ReverseLaw K X := by
  have covers := book K X m s n
  constructor
  · intro v hv d eq u hu e t
    obtain ⟨r,mem,h⟩ := (covers v hv).2 d
    have ok := List.all_eq_true.mp nine_table r mem
    have same := Int.ofNat_inj.mp (h.value.symm.trans eq)
    apply Classical.byContradiction
    intro no
    simp [valid9,same,(h.offers u hu e).1 t no] at ok
  · intro v hv d eq u hu e t
    obtain ⟨r,mem,h⟩ := (covers v hv).2 d
    have ok := List.all_eq_true.mp nine_table r mem
    have same := Int.ofNat_inj.mp (h.value.symm.trans eq)
    apply Classical.byContradiction
    intro no
    simp [valid9,same,(h.offers u hu e).2.1 t no] at ok
  · intro v hv d eq i j hi hj a b ti tj zi zj
    obtain ⟨r,mem,h⟩ := (covers v hv).1 d
    have ok := List.all_eq_true.mp eight_table r mem
    have same := Int.ofNat_inj.mp (h.value.symm.trans eq)
    simp [valid8,same,(h.offers i hi a).2.2.1 ti zi,(h.offers j hj b).2.2.2 tj zj] at ok

end Erdos151.Order67.Failure
