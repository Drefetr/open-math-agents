import order67_lean.histogram27.Boundary

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

-- Check the live contract by both its public name and its full expansion.
example (G : Host) : RegionCaps G → Histogram27 G := histogram27

example {G : Host} (caps : RegionCaps G) :
    ∀ S, Local27 G S → 125 ≤ edges (inherited G S) → barePairs G S ≤ 4 →
      mass G (complement S) S ≤ 101 →
        ∃ y, ¬ S y ∧ into G S y = 1 ∧ count (near G S y) = 5 ∧ mass G (near G S y) S = 9 :=
  histogram27 caps

example {G : Host} (caps : RegionCaps G) (hall : Hall27 G) (S : Set67) (h : Local27 G S) :
    edges (inherited G S) ≤ 124 := ceiling caps hall h

example {F : Host} (tf : ∀ x y z, ¬ Tri F x y z) :
    Ramsey.Upper F 4 13 ∧ Ramsey.Upper F 5 17 := ⟨Ramsey.five tf,Ramsey.six tf⟩

example : startRows.length = 6575 ∧ startRows.Nodup ∧ (∀ p, p ∈ startRows ↔ Start p) :=
  ⟨startRows_length,startRows_nodup,mem_startRows⟩

example (p : Row) : (Start p ∧ blocked outer p = false) ↔ p = ⟨0,2,15,23⟩ :=
  exact_census p

example (r : Row) : Admissible inner r ↔ r = ⟨0,1,4,0⟩ := exact_singleton r

example {F : Host} {P : Set67} {k : V → Nat} {s w : Nat} (v : Valid F P k s w)
    (degree : DegreeOK F P k) : ∀ d, replay d s w (hist k P) := fun d => replay_ok d v degree

example {G F : Host} {P : Set67} {k : V → Nat} (v : Valid F P k 0 0)
    (h : hist k P = ⟨0,2,15,23⟩) (sub : Sub F G)
    (good : ∀ y, P y → ∀ A : Set67, (∀ x, A x → nbr G P y x) → Floors (count A) (cost k A))
    (y : V) (out : P y) (one : k y = 1) :
    hist k (nbr G P y) = ⟨0,1,4,0⟩ ∧ count (nbr G P y) = 5 ∧ cost k (nbr G P y) = 9 :=
  ambient v h sub good y out one

#print axioms barePart_twice
#print axioms atMostTwo
#print axioms missedEight
#print axioms missedSeven
#print axioms floors
#print axioms Ramsey.five
#print axioms Ramsey.six
#print axioms independent_of_size
#print axioms mantel
#print axioms internal
#print axioms crossing
#print axioms clipped
#print axioms all_light
#print axioms startRows_nodup
#print axioms startRows_length
#print axioms mem_startRows
#print axioms weaken
#print axioms Real.weaken
#print axioms allowed
#print axioms expensive
#print axioms visit_super
#print axioms visit
#print axioms terminal
#print axioms prefix_ok
#print axioms replay_ok
#print axioms initial
#print axioms replay_comparison
#print axioms option_super
#print axioms degree_ok
#print axioms call_smaller
#print axioms fewer_smaller
#print axioms rejectInside
#print axioms rejectCross
#print axioms rejectPrefix
#print axioms exact_census
#print axioms exact_singleton
#print axioms census
#print axioms singleton
#print axioms weighted
#print axioms ambient
#print axioms exterior_row
#print axioms histogram27
#print axioms ceiling
#print axioms dropped_branch
#print axioms changed_coordinate
#print axioms missing_exclusion
#print axioms bad_six
#print axioms survivor_cost
#print axioms singleton_gap
#print axioms Boundary.ambient_strict

end Erdos151.Order67.Weighted27
