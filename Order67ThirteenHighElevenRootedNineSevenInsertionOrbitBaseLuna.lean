import Order67ThirteenHighElevenRootedNineSevenCrossingTablePrefixLuna

/-! Kernel-transparent sorting for the finite rooted orbit check. -/
namespace Erdos151.Order67

def rootedActTailInsertion (l : List Nat) (σ : Equiv.Perm (Fin 6)) : List Nat :=
  (l.map fun m => rootedActMask m σ).insertionSort (· ≤ ·)

theorem rootedActTailInsertion_eq (l : List Nat) (σ : Equiv.Perm (Fin 6)) :
    rootedActTailInsertion l σ = rootedActTail l σ := by
  simp [rootedActTailInsertion, rootedActTail, List.mergeSort_eq_insertionSort]

def rootedTailCanonicalInsertionBool (l : List Nat) : Bool :=
  rootedRootPermutations.all
    (fun σ => decide (rootedTailCode l ≤ rootedTailCode (rootedActTailInsertion l σ)))

theorem rootedTailCanonicalInsertionBool_eq (l : List Nat) :
    rootedTailCanonicalInsertionBool l = rootedTailCanonicalBool l := by
  simp [rootedTailCanonicalInsertionBool, rootedTailCanonicalBool,
    rootedActTailInsertion_eq]

def rootedTailAdmissibleInsertionBool (l : List Nat) : Bool :=
  (l.length == 6) &&
  rootedPairwiseLeBool l &&
  l.all (fun m => rootedAllowedMasks.contains m) &&
  (List.finRange 6).all (fun j =>
    decide (2 ≤ rootedColumnCount l j) && decide (rootedColumnCount l j ≤ 4)) &&
  decide (10 ≤ rootedTailWeight l) &&
  rootedTailCanonicalInsertionBool l

theorem rootedTailAdmissibleInsertionBool_eq (l : List Nat) :
    rootedTailAdmissibleInsertionBool l = rootedTailAdmissibleBool l := by
  simp [rootedTailAdmissibleInsertionBool, rootedTailAdmissibleBool,
    rootedTailCanonicalInsertionBool_eq]

def rootedTailTripleChunkInsertion (first second third : Nat) : List (List Nat) :=
  ((rootedSortedExtensionsAtLeast 3 third
      (10 - rootedMaskWeight first - rootedMaskWeight second - rootedMaskWeight third)).map
        fun tail => first :: second :: third :: tail).filter rootedTailAdmissibleInsertionBool

def rootedSecondChunkInsertion (first second : Nat) : List (List Nat) :=
  (rootedAllowedMasks.filter (fun third => decide (second ≤ third))).flatMap
    (rootedTailTripleChunkInsertion first second)

def rootedFirstChunkInsertion (first : Nat) : List (List Nat) :=
  (rootedAllowedMasks.filter (fun second => decide (first ≤ second))).flatMap
    (rootedSecondChunkInsertion first)

theorem rootedTailTripleChunkInsertion_eq (first second third : Nat) :
    rootedTailTripleChunkInsertion first second third = rootedTailTripleChunk first second third := by
  unfold rootedTailTripleChunkInsertion rootedTailTripleChunk
  have hPred : rootedTailAdmissibleInsertionBool = rootedTailAdmissibleBool :=
    funext rootedTailAdmissibleInsertionBool_eq
  rw [hPred]

theorem rootedSecondChunkInsertion_eq (first second : Nat) :
    rootedSecondChunkInsertion first second = rootedSecondChunk first second := by
  unfold rootedSecondChunkInsertion rootedSecondChunk
  apply List.flatMap_congr
  intro third _
  exact rootedTailTripleChunkInsertion_eq first second third

theorem rootedFirstChunkInsertion_eq (first : Nat) :
    rootedFirstChunkInsertion first = rootedFirstChunk first := by
  unfold rootedFirstChunkInsertion rootedFirstChunk
  apply List.flatMap_congr
  intro second _
  exact rootedSecondChunkInsertion_eq first second

#print axioms rootedActTailInsertion_eq
#print axioms rootedTailCanonicalInsertionBool_eq
#print axioms rootedTailAdmissibleInsertionBool_eq
#print axioms rootedTailTripleChunkInsertion_eq
#print axioms rootedSecondChunkInsertion_eq
#print axioms rootedFirstChunkInsertion_eq

end Erdos151.Order67
