import Order67ThirteenHighElevenRootedNineSevenInsertionOrbitBaseLuna

/-! A single explicit orbit move rejects one rooted tail without enumerating
the full orbit in the kernel. -/
namespace Erdos151.Order67

def rootedWitnessTail : List Nat := [12, 12, 17, 18, 33, 34]
def rootedWitnessSwap : Equiv.Perm (Fin 6) := Equiv.swap (2 : Fin 6) 4

theorem rooted_witness_swap_mem : rootedWitnessSwap ∈ rootedRootPermutations := by
  decide +kernel

theorem rooted_witness_swap_lowers_code :
    rootedTailCode (rootedActTailInsertion rootedWitnessTail rootedWitnessSwap) <
      rootedTailCode rootedWitnessTail := by
  decide +kernel

theorem rooted_witness_tail_not_canonical :
    rootedTailCanonicalInsertionBool rootedWitnessTail = false := by
  cases h : rootedTailCanonicalInsertionBool rootedWitnessTail with
  | false => exact h
  | true =>
      have hall := List.all_eq_true.mp h rootedWitnessSwap rooted_witness_swap_mem
      have htest :
          decide (rootedTailCode rootedWitnessTail ≤
            rootedTailCode (rootedActTailInsertion rootedWitnessTail rootedWitnessSwap)) = false := by
        decide +kernel
      rw [htest] at hall
      contradiction

#print axioms rooted_witness_swap_mem
#print axioms rooted_witness_swap_lowers_code
#print axioms rooted_witness_tail_not_canonical

end Erdos151.Order67
