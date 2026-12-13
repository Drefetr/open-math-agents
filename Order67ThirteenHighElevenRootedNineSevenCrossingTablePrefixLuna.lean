import Order67ThirteenHighElevenRootedNineSevenSortedRowsLuna
import Mathlib.Data.Fin.VecNotation

/-! A kernel-computed catalogue for the six nonroot omission rows. -/
namespace Erdos151.Order67

open Finset
open RankTwelveSupport

def rootedMaskSupport (m : Nat) : Finset (Fin 6) :=
  Finset.univ.filter fun j => m.testBit j

def rootedComputableRowMask (r : Finset (Fin 6)) : Nat :=
  encodeRow (fun j => decide (j ∈ r))

theorem rootedComputableRowMask_eq (r : Finset (Fin 6)) :
    rootedComputableRowMask r = rootedRowMask r := by
  classical
  simp [rootedComputableRowMask, rootedRowMask]

def rootedActMask (m : Nat) (σ : Equiv.Perm (Fin 6)) : Nat :=
  rootedComputableRowMask ((rootedMaskSupport m).map σ.toEmbedding)

def rootedActTail (l : List Nat) (σ : Equiv.Perm (Fin 6)) : List Nat :=
  (l.map fun m => rootedActMask m σ).mergeSort (· ≤ ·)

def rootedRawNonrootMasks (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7) : List Nat :=
  (((Finset.univ.erase i₀).sort (· ≤ ·)).map fun i => rootedRowMask (rows i))

theorem rootedMaskSupport_row (r : Finset (Fin 6)) :
    rootedMaskSupport (rootedRowMask r) = r := by
  ext j
  simp [rootedMaskSupport, rootedRowMask, encodeRow_test]

theorem rootedActMask_row (r : Finset (Fin 6)) (σ : Equiv.Perm (Fin 6)) :
    rootedActMask (rootedRowMask r) σ = rootedRowMask (r.map σ.toEmbedding) := by
  unfold rootedActMask
  rw [rootedComputableRowMask_eq]
  simp [rootedMaskSupport_row]

theorem rootedActTail_relabel (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7)
    (σ : Equiv.Perm (Fin 6)) :
    rootedActTail (sortedNonrootMasks rows i₀) σ =
      sortedNonrootMasks (relabelRootedRows rows σ) i₀ := by
  let raw := rootedRawNonrootMasks rows i₀
  let rawσ := rootedRawNonrootMasks (relabelRootedRows rows σ) i₀
  have hmap : raw.map (fun m => rootedActMask m σ) = rawσ := by
    simp [raw, rawσ, rootedRawNonrootMasks, relabelRootedRows, rootedActMask_row]
  have hbase : List.Perm (sortedNonrootMasks rows i₀) raw := by
    simp [sortedNonrootMasks, raw, rootedRawNonrootMasks, List.mergeSort_perm]
  have haction : List.Perm ((sortedNonrootMasks rows i₀).map (fun m => rootedActMask m σ)) rawσ := by
    rw [← hmap]
    exact hbase.map _
  have hleft : List.Perm (rootedActTail (sortedNonrootMasks rows i₀) σ) rawσ.mergeSort := by
    unfold rootedActTail
    exact (List.mergeSort_perm _ _).trans
      (haction.trans (List.mergeSort_perm _ _).symm)
  have hright : sortedNonrootMasks (relabelRootedRows rows σ) i₀ = rawσ.mergeSort := by
    simp [sortedNonrootMasks, rawσ, rootedRawNonrootMasks]
  rw [hright]
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _)
    (List.pairwise_mergeSort' _ _) hleft

theorem rootedActTail_relabel_comp (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7)
    (σ τ : Equiv.Perm (Fin 6)) :
    rootedActTail (sortedNonrootMasks (relabelRootedRows rows σ) i₀) τ =
      sortedNonrootMasks (relabelRootedRows rows (σ.trans τ)) i₀ := by
  rw [rootedActTail_relabel]
  congr 1
  funext i
  simp [relabelRootedRows, Finset.map_map, Equiv.trans_apply]

def rootedTailCode (l : List Nat) : Nat := rootedMaskListCode l

def rootedFixesRootPairBool (σ : Equiv.Perm (Fin 6)) : Bool :=
  ((σ 0 == 0) || (σ 0 == 1)) && ((σ 1 == 0) || (σ 1 == 1))

theorem rootedFixesRootPairBool_iff (σ : Equiv.Perm (Fin 6)) :
    rootedFixesRootPairBool σ = true ↔ fixesRootPair σ := by
  simp [rootedFixesRootPairBool, fixesRootPair, Bool.or_eq_true]

def rootedRootPermutations : List (Equiv.Perm (Fin 6)) :=
  [Equiv.refl (Fin 6),
   (Equiv.swap (4 : Fin 6) 5),
   (Equiv.swap (3 : Fin 6) 4),
   ((Equiv.swap (3 : Fin 6) 4).trans (Equiv.swap (3 : Fin 6) 5)),
   ((Equiv.swap (3 : Fin 6) 5).trans (Equiv.swap (3 : Fin 6) 4)),
   (Equiv.swap (3 : Fin 6) 5),
   (Equiv.swap (2 : Fin 6) 3),
   ((Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap (4 : Fin 6) 5)),
   ((Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap (2 : Fin 6) 4)),
   (((Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 5)),
   (((Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 4)),
   ((Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap (2 : Fin 6) 5)),
   ((Equiv.swap (2 : Fin 6) 4).trans (Equiv.swap (2 : Fin 6) 3)),
   (((Equiv.swap (2 : Fin 6) 4).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 3)),
   (Equiv.swap (2 : Fin 6) 4),
   ((Equiv.swap (2 : Fin 6) 4).trans (Equiv.swap (2 : Fin 6) 5)),
   ((Equiv.swap (2 : Fin 6) 4).trans (Equiv.swap (3 : Fin 6) 5)),
   (((Equiv.swap (2 : Fin 6) 4).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 5)),
   (((Equiv.swap (2 : Fin 6) 5).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 3)),
   ((Equiv.swap (2 : Fin 6) 5).trans (Equiv.swap (2 : Fin 6) 3)),
   ((Equiv.swap (2 : Fin 6) 5).trans (Equiv.swap (2 : Fin 6) 4)),
   (Equiv.swap (2 : Fin 6) 5),
   (((Equiv.swap (2 : Fin 6) 5).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 4)),
   ((Equiv.swap (2 : Fin 6) 5).trans (Equiv.swap (3 : Fin 6) 4)),
   (Equiv.swap (0 : Fin 6) 1),
   ((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (4 : Fin 6) 5)),
   ((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (3 : Fin 6) 4)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (3 : Fin 6) 4)).trans (Equiv.swap (3 : Fin 6) 5)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (3 : Fin 6) 5)).trans (Equiv.swap (3 : Fin 6) 4)),
   ((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (3 : Fin 6) 5)),
   ((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 3)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (4 : Fin 6) 5)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 4)),
   ((((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 5)),
   ((((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 4)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 5)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 3)),
   ((((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 3)),
   ((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 4)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 5)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (3 : Fin 6) 5)),
   ((((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 5)),
   ((((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 4)).trans (Equiv.swap (2 : Fin 6) 3)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 3)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 4)),
   ((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 5)),
   ((((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (2 : Fin 6) 3)).trans (Equiv.swap (2 : Fin 6) 4)),
   (((Equiv.swap (0 : Fin 6) 1).trans (Equiv.swap (2 : Fin 6) 5)).trans (Equiv.swap (3 : Fin 6) 4))]

def rootedTailCanonicalBool (l : List Nat) : Bool :=
  rootedRootPermutations.all
    (fun σ => decide (rootedTailCode l ≤ rootedTailCode (rootedActTail l σ)))

def rootedTailCanonical (l : List Nat) : Prop := rootedTailCanonicalBool l = true

theorem rootedRootPermutations_mem_rootPair {σ : Equiv.Perm (Fin 6)}
    (hσ : σ ∈ rootedRootPermutations) : σ ∈ rootPairPermutations := by
  have hfix : rootedRootPermutations.all rootedFixesRootPairBool = true := by
    decide +kernel
  have hfix' : fixesRootPair σ :=
    (rootedFixesRootPairBool_iff σ).mp (List.all_eq_true.mp hfix σ hσ)
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hfix'⟩

theorem fixesRootPair_trans {σ τ : Equiv.Perm (Fin 6)}
    (hσ : fixesRootPair σ) (hτ : fixesRootPair τ) :
    fixesRootPair (σ.trans τ) := by
  have hτ0 : τ 0 = 0 ∨ τ 0 = 1 := by simpa using hτ.1
  have hτ1 : τ 1 = 0 ∨ τ 1 = 1 := by simpa using hτ.2
  have hσ0 : σ 0 = 0 ∨ σ 0 = 1 := by simpa using hσ.1
  have hσ1 : σ 1 = 0 ∨ σ 1 = 1 := by simpa using hσ.2
  constructor
  · change τ (σ 0) ∈ ({0, 1} : Finset (Fin 6))
    rcases hσ0 with h | h
    · simpa [h] using hτ.1
    · simpa [h] using hτ.2
  · change τ (σ 1) ∈ ({0, 1} : Finset (Fin 6))
    rcases hσ1 with h | h
    · simpa [h] using hτ.1
    · simpa [h] using hτ.2

theorem rootedTailCanonical_of_orbit_minimum
    (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7) (σ : Equiv.Perm (Fin 6))
    (hσ : σ ∈ rootPairPermutations)
    (hmin : ∀ τ ∈ rootPairPermutations,
      rootedOrbitCode rows i₀ σ ≤ rootedOrbitCode rows i₀ τ) :
    rootedTailCanonical (sortedNonrootMasks (relabelRootedRows rows σ) i₀) := by
  classical
  apply List.all_eq_true.mpr
  intro τ hτ
  have hτ' := rootedRootPermutations_mem_rootPair hτ
  have hcomp : σ.trans τ ∈ rootPairPermutations :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fixesRootPair_trans (Finset.mem_filter.mp hσ).2 (Finset.mem_filter.mp hτ').2⟩
  have h := hmin (σ.trans τ) hcomp
  apply of_decide_eq_true
  simpa [rootedOrbitCode, rootedTailCode, rootedActTail_relabel_comp] using h

def rootedAllowedMasks : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48]

def rootedMaskWeight (m : Nat) : Nat := (rootedMaskSupport m).card

def rootedTailWeight (l : List Nat) : Nat :=
  (l.map rootedMaskWeight).sum

theorem rootedTailWeight_cons (m : Nat) (l : List Nat) :
    rootedTailWeight (m :: l) = rootedMaskWeight m + rootedTailWeight l := by
  simp [rootedTailWeight]

def rootedSortedExtensions : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, lo =>
      (rootedAllowedMasks.filter (fun m => lo ≤ m)).flatMap fun m =>
        (rootedSortedExtensions n m).map fun tail => m :: tail

def rootedSortedExtensionsAtLeast : Nat → Nat → Nat → List (List Nat)
  | 0, _, need => if need == 0 then [[]] else []
  | n + 1, lo, need =>
      if need > 2 * (n + 1) then [] else
        (rootedAllowedMasks.filter (fun m => decide (lo ≤ m))).flatMap fun m =>
          (rootedSortedExtensionsAtLeast n m (need - rootedMaskWeight m)).map
            fun tail => m :: tail

def rootedColumnCount (l : List Nat) (j : Fin 6) : Nat :=
  (if (3 : Nat).testBit j then 1 else 0) + (l.filter fun m => m.testBit j).length

def rootedPairwiseLeBool : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (x ≤ y)) && rootedPairwiseLeBool xs

def rootedTailAdmissibleBool (l : List Nat) : Bool :=
  (l.length == 6) &&
  rootedPairwiseLeBool l &&
  l.all (fun m => rootedAllowedMasks.contains m) &&
  (List.finRange 6).all (fun j =>
    decide (2 ≤ rootedColumnCount l j) && decide (rootedColumnCount l j ≤ 4)) &&
  decide (10 ≤ rootedTailWeight l) &&
  rootedTailCanonicalBool l

def rootedTailAdmissible (l : List Nat) : Prop :=
  l.length = 6 ∧
  List.Pairwise (· ≤ ·) l ∧
  (∀ m ∈ l, m ∈ rootedAllowedMasks) ∧
  (∀ j : Fin 6, 2 ≤ rootedColumnCount l j ∧ rootedColumnCount l j ≤ 4) ∧
  10 ≤ rootedTailWeight l ∧
  rootedTailCanonical l

theorem rootedPairwiseLeBool_eq_true (l : List Nat) :
    rootedPairwiseLeBool l = true ↔ List.Pairwise (· ≤ ·) l := by
  induction l with
  | nil => simp [rootedPairwiseLeBool]
  | cons x xs ih =>
      simp [rootedPairwiseLeBool, ih, List.pairwise_cons, decide_eq_true_eq,
        List.all_eq_true]

theorem rootedTailAdmissibleBool_eq_true (l : List Nat) :
    rootedTailAdmissibleBool l = true ↔ rootedTailAdmissible l := by
  simp [rootedTailAdmissibleBool, rootedTailAdmissible, rootedPairwiseLeBool_eq_true,
    rootedTailCanonical, List.all_eq_true, decide_eq_true_eq, List.mem_finRange, and_assoc]

def rootedTailChunk (first : Nat) : List (List Nat) :=
  ((rootedSortedExtensionsAtLeast 5 first (10 - rootedMaskWeight first)).map fun tail => first :: tail).filter
    rootedTailAdmissibleBool

def rootedTailPairChunk (first second : Nat) : List (List Nat) :=
  ((rootedSortedExtensionsAtLeast 4 second
      (10 - rootedMaskWeight first - rootedMaskWeight second)).map
        fun tail => first :: second :: tail).filter rootedTailAdmissibleBool

def rootedTailTripleChunk (first second third : Nat) : List (List Nat) :=
  ((rootedSortedExtensionsAtLeast 3 third
      (10 - rootedMaskWeight first - rootedMaskWeight second - rootedMaskWeight third)).map
        fun tail => first :: second :: third :: tail).filter rootedTailAdmissibleBool

def rootedSecondChunk (first second : Nat) : List (List Nat) :=
  (rootedAllowedMasks.filter (fun third => decide (second ≤ third))).flatMap
    (rootedTailTripleChunk first second)

def rootedFirstChunk (first : Nat) : List (List Nat) :=
  (rootedAllowedMasks.filter (fun second => decide (first ≤ second))).flatMap
    (rootedSecondChunk first)

def rootedNineSevenCrossingTable : List (List Nat) :=
  rootedAllowedMasks.flatMap rootedFirstChunk

theorem rootedActMask_lt_64 (m : Nat) (σ : Equiv.Perm (Fin 6)) :
    rootedActMask m σ < 64 := encodeRow_lt _

theorem rootedAllowedMasks_iff (m : Nat) :
    m ∈ rootedAllowedMasks ↔ m < 64 ∧ (rootedMaskSupport m).card ≤ 2 := by
  by_cases hm : m < 64
  · interval_cases m <;> decide +kernel
  · have hnot : m ∉ rootedAllowedMasks := by
      intro h
      simp [rootedAllowedMasks] at h
      omega
    simp [hnot, hm]

theorem rootedMaskWeight_le_two {m : Nat} (hm : m ∈ rootedAllowedMasks) :
    rootedMaskWeight m ≤ 2 := by
  exact (rootedAllowedMasks_iff m).mp hm |>.2

theorem rootedTailWeight_le_two_mul_length {l : List Nat}
    (hall : ∀ m ∈ l, m ∈ rootedAllowedMasks) :
    rootedTailWeight l ≤ 2 * l.length := by
  induction l with
  | nil => simp [rootedTailWeight]
  | cons a tail ih =>
      have ha : a ∈ rootedAllowedMasks := hall a (by simp)
      have htail : ∀ m ∈ tail, m ∈ rootedAllowedMasks := by
        intro m hm
        exact hall m (by simp [hm])
      have hrec := ih htail
      rw [rootedTailWeight_cons]
      simp only [List.length_cons]
      have hwa := rootedMaskWeight_le_two ha
      omega

theorem mem_rootedSortedExtensions_of_pairwise {l : List Nat} {lo : Nat}
    (hsort : List.Pairwise (· ≤ ·) l)
    (hallowed : ∀ m ∈ l, m ∈ rootedAllowedMasks)
    (hlower : ∀ m ∈ l, lo ≤ m) :
    l ∈ rootedSortedExtensions l.length lo := by
  induction l generalizing lo with
  | nil => simp [rootedSortedExtensions]
  | cons a tail ih =>
      have hcons := List.pairwise_cons.mp hsort
      rcases hcons with ⟨hForall, htailSort⟩
      have ha : a ∈ rootedAllowedMasks := hallowed a (by simp)
      have haLo : lo ≤ a := hlower a (by simp)
      have htailAllowed : ∀ m ∈ tail, m ∈ rootedAllowedMasks := by
        intro m hm
        exact hallowed m (by simp [hm])
      have htailLower : ∀ m ∈ tail, a ≤ m := by
        intro m hm
        exact hForall m hm
      have htailMem := ih htailSort htailAllowed htailLower
      simp only [rootedSortedExtensions, List.length_cons, List.mem_flatMap]
      refine ⟨a, ?_, ?_⟩
      · apply List.mem_filter.mpr
        exact ⟨ha, decide_eq_true haLo⟩
      · apply List.mem_map.mpr
        exact ⟨tail, htailMem, rfl⟩

theorem mem_rootedSortedExtensionsAtLeast {l : List Nat} {lo need : Nat}
    (hsort : List.Pairwise (· ≤ ·) l)
    (hallowed : ∀ m ∈ l, m ∈ rootedAllowedMasks)
    (hlower : ∀ m ∈ l, lo ≤ m)
    (hweight : need ≤ rootedTailWeight l) :
    l ∈ rootedSortedExtensionsAtLeast l.length lo need := by
  induction l generalizing lo need with
  | nil =>
      have hn : need = 0 := by
        simp [rootedTailWeight] at hweight
        omega
      simp [rootedSortedExtensionsAtLeast, hn]
  | cons a tail ih =>
      have hcons := List.pairwise_cons.mp hsort
      rcases hcons with ⟨hForall, htailSort⟩
      have ha : a ∈ rootedAllowedMasks := hallowed a (by simp)
      have haLo : lo ≤ a := hlower a (by simp)
      have htailAllowed : ∀ m ∈ tail, m ∈ rootedAllowedMasks := by
        intro m hm
        exact hallowed m (by simp [hm])
      have htailLower : ∀ m ∈ tail, a ≤ m := by
        intro m hm
        exact hForall m hm
      have htailWeight : need - rootedMaskWeight a ≤ rootedTailWeight tail := by
        rw [rootedTailWeight_cons] at hweight
        omega
      have hweightCap := rootedTailWeight_le_two_mul_length hallowed
      rw [rootedTailWeight_cons] at hweightCap
      have hcap : need ≤ 2 * (tail.length + 1) := by
        have hlen : (a :: tail).length = tail.length + 1 := by simp
        omega
      have htailMem := ih htailSort htailAllowed htailLower htailWeight
      simp only [rootedSortedExtensionsAtLeast, List.length_cons]
      rw [if_neg (by omega : ¬ need > 2 * (tail.length + 1))]
      simp only [List.mem_flatMap]
      refine ⟨a, ?_, ?_⟩
      · apply List.mem_filter.mpr
        exact ⟨ha, decide_eq_true haLo⟩
      · apply List.mem_map.mpr
        exact ⟨tail, htailMem, rfl⟩

theorem rootedTailAdmissible_mem {l : List Nat} (h : rootedTailAdmissible l) :
    l ∈ rootedNineSevenCrossingTable := by
  rcases h with ⟨hlen, hsort, hallowed, hcols, hweight, hcanon⟩
  cases l with
  | nil => simp at hlen
  | cons first rest =>
      cases rest with
      | nil => simp at hlen
      | cons second rest2 =>
          cases rest2 with
          | nil => simp at hlen
          | cons third tail =>
              have htailLen : tail.length = 3 := by simp at hlen; omega
              have hpair1 := List.pairwise_cons.mp hsort
              rcases hpair1 with ⟨hForall1, hrestSort1⟩
              have hsecondLower : first ≤ second := hForall1 second (by simp)
              have hpair2 := List.pairwise_cons.mp hrestSort1
              rcases hpair2 with ⟨hForall2, hrestSort2⟩
              have hthirdLower : second ≤ third := hForall2 third (by simp)
              have hpair3 := List.pairwise_cons.mp hrestSort2
              rcases hpair3 with ⟨hForall3, htailSort⟩
              have htailAllowed : ∀ m ∈ tail, m ∈ rootedAllowedMasks := by
                intro m hm
                exact hallowed m (by simp [hm])
              have htailLower : ∀ m ∈ tail, third ≤ m := by
                intro m hm
                exact hForall3 m hm
              have hfirst : first ∈ rootedAllowedMasks := hallowed first (by simp)
              have hsecond : second ∈ rootedAllowedMasks := hallowed second (by simp)
              have hthird : third ∈ rootedAllowedMasks := hallowed third (by simp)
              have htailWeight :
                  10 - rootedMaskWeight first - rootedMaskWeight second -
                    rootedMaskWeight third ≤ rootedTailWeight tail := by
                rw [rootedTailWeight_cons, rootedTailWeight_cons,
                  rootedTailWeight_cons] at hweight
                omega
              have htailMem :=
                mem_rootedSortedExtensionsAtLeast htailSort htailAllowed htailLower htailWeight
              have htriple : first :: second :: third :: tail ∈
                  rootedTailTripleChunk first second third := by
                unfold rootedTailTripleChunk
                apply List.mem_filter.mpr
                constructor
                · exact List.mem_map.mpr ⟨tail, by simpa [htailLen] using htailMem, rfl⟩
                · have hadm : rootedTailAdmissible (first :: second :: third :: tail) :=
                    ⟨by simpa using hlen, hsort, hallowed, hcols, hweight, hcanon⟩
                  exact (rootedTailAdmissibleBool_eq_true _).mpr hadm
              have hsecondChunk : first :: second :: third :: tail ∈
                  rootedSecondChunk first second := by
                unfold rootedSecondChunk
                apply List.mem_flatMap.mpr
                exact ⟨third, List.mem_filter.mpr ⟨hthird, decide_eq_true hthirdLower⟩,
                  htriple⟩
              have hfirstChunk : first :: second :: third :: tail ∈
                  rootedFirstChunk first := by
                unfold rootedFirstChunk
                apply List.mem_flatMap.mpr
                exact ⟨second, List.mem_filter.mpr ⟨hsecond, decide_eq_true hsecondLower⟩,
                  hsecondChunk⟩
              exact List.mem_flatMap.mpr ⟨first, hfirst, hfirstChunk⟩

theorem rooted_root_permutations_length : rootedRootPermutations.length = 48 := by
  decide +kernel

end Erdos151.Order67
