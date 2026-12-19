import order67_lean.reduction.Host
import order67_lean.reduction.Invariants
import order67_lean.reduction.NormalForm
import order67_lean.reduction.Sanity

/-! Separate client. The first example fixes the interface independently of type
inference at a call site. The second consumes the result and the transfers. -/

open Erdos151.Order67.Reduction

example (G : Graph (Fin 67)) (h4 : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) :
    ∃ H, K4Free H ∧ Cap H ∧ ¬ Colourable (marked H) ∧
      (∀ ⦃x y⦄, Bare G x y → Bare H x y) ∧
      (∀ v, bareDegree G v ≤ bareDegree H v) ∧
      (∀ v, 6 ≤ bareDegree G v → 6 ≤ bareDegree H v) ∧
      highCount G ≤ highCount H ∧
      Sub (marked H) (marked G) ∧ (∀ S, Safe H S → Safe G S) ∧
      (∀ Q, Witness H Q ↔ Witness G Q) ∧
      NoSigning H ∧ Complete H ∧ (∀ v, 6 ≤ degree H v ∧ degree H v ≤ 13) ∧
      ∃ J, TrimTo G J ∧ NoSigning J ∧ FillTo J H :=
  reduce67 G h4 cap bad

example (G : Graph (Fin 67)) (h4 : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) :
    ∃ H, K4Free H ∧ Cap H ∧ ¬ Colourable (marked H) ∧
      NoSigning H ∧ Complete H ∧ highCount G ≤ highCount H ∧
      critical H = critical G ∧ active H = active G ∧
      supportSize H = supportSize G ∧ criticalExcess H = criticalExcess G ∧
      potential H = potential G ∧ inducedExcess H ≤ inducedExcess G ∧
      debt H ≤ debt G ∧ bareExcess G ≤ bareExcess H := by
  obtain ⟨H,k,c,n,b,_,_,h,sub,_,w,s,d,_,_⟩ := reduce67 G h4 cap bad
  exact ⟨H,k,c,n,s,d,h,critical_eq w,active_eq w,transfer_counts w b sub⟩

#check reduce67
#check transfer_counts
#check noSigning_iff
#print axioms reduce67
#print axioms reduce
#print axioms extend_good
#print axioms Minimal.avoids
#print axioms Good.restore_edge
#print axioms Minimal.two_triangles
#print axioms exists_minimal
#print axioms minimal_iff
#print axioms noncolourable_iff_witness
#print axioms Admissible.untouched
#print axioms Admissible.destroyed
#print axioms Admissible.positive_bare
#print axioms Admissible.trim_safe
#print axioms Admissible.trim_bare
#print axioms Admissible.trim_marked
#print axioms Admissible.trim_witness_iff
#print axioms Admissible.trim_cap
#print axioms Admissible.trim_noncolourable
#print axioms Admissible.trim_decreases
#print axioms sign_until_stable
#print axioms Gap.fill_bare
#print axioms Gap.fill_k4free
#print axioms Gap.fill_tri_iff
#print axioms Gap.fill_marked
#print axioms Gap.fill_noSigning_iff
#print axioms Gap.fill_cap
#print axioms Gap.fill_decreases
#print axioms complete_gaps
#print axioms FillTo.marked_eq
#print axioms FillTo.tri_iff
#print axioms TrimTo.witness_iff
#print axioms FillTo.witness_iff
#print axioms safe_neighbourhood
#print axioms bareDegree_mono
#print axioms high_mono
#print axioms highCount_mono
#print axioms degree_split
#print axioms degree_le
#print axioms moore_bound
#print axioms diameter_bound
#print axioms degree_ge
#print axioms critical_eq
#print axioms active_eq
#print axioms transfer_counts
#print axioms inherited_iff
#print axioms recomputed_sub_inherited
#print axioms marked_iff
#print axioms safe_iff
#print axioms complete_iff
#print axioms count_eq_length
#print axioms cap_iff
#print axioms k4free_iff
#print axioms noSigning_iff
#print axioms Sanity.untouched
#print axioms Sanity.destroyed
#print axioms Sanity.bare_addition
#print axioms Sanity.inherited_only
