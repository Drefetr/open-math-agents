import Order67TriangleFreeAtlasEightBase
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.OfFn

/-! Computable finite helpers for checking compact atlas certificates. The
subset enumerator and Bool support comparison avoid classical Finset equality
inside certificate decisions. -/

namespace Erdos151.Order67

/-- Enumerate all subsets of a finite list without using `Finset.powerset`. -/
def atlasListSubsets {α : Type*} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | a :: l =>
      let rest := atlasListSubsets l
      rest ++ rest.map (fun s => insert a s)

theorem atlasListSubsets_complete {α : Type*} [DecidableEq α] (l : List α)
    (M : Finset α) (hM : M ⊆ l.toFinset) : M ∈ atlasListSubsets l := by
  induction l generalizing M with
  | nil =>
      have he : M = ∅ := by simpa using hM
      simpa [atlasListSubsets, he]
  | cons a l ih =>
      by_cases ha : a ∈ M
      · have hErase : M.erase a ⊆ l.toFinset := by
          intro x hx
          have hxM : x ∈ M := (Finset.mem_erase.mp hx).2
          have hxSub : x ∈ (a :: l).toFinset := hM hxM
          have hxSub' : x = a ∨ x ∈ l := by simpa using hxSub
          rcases hxSub' with rfl | hxL
          · exact False.elim ((Finset.mem_erase.mp hx).1 rfl)
          · exact List.mem_toFinset.mpr hxL
        have hRec := ih (M.erase a) hErase
        have hmem : insert a (M.erase a) ∈
            (atlasListSubsets l).map (fun s => insert a s) :=
          List.mem_map.mpr ⟨M.erase a, hRec, rfl⟩
        have hUnion : insert a (M.erase a) = M := by
          ext x
          simp [ha]
        rw [← hUnion]
        simp [atlasListSubsets, hmem]
      · have hSub : M ⊆ l.toFinset := by
          intro x hx
          have hxL : x ∈ (a :: l).toFinset := hM hx
          have hxL' : x = a ∨ x ∈ l := by simpa using hxL
          rcases hxL' with hxa | hxL
          · subst x
            exact False.elim (ha hx)
          · exact List.mem_toFinset.mpr hxL
        have hRec := ih M hSub
        change M ∈ (atlasListSubsets l) ++
          (atlasListSubsets l).map (fun s => insert a s)
        exact List.mem_append_left _ hRec

theorem atlasFinset_mem_listSubsets {n : Nat} (M : Finset (Fin n)) :
    M ∈ atlasListSubsets (List.finRange n) := by
  apply atlasListSubsets_complete
  intro i hi
  exact List.mem_toFinset.mpr (List.mem_finRange i)

/-- Extensional agreement of two supports, suitable for deriving Finset
equality after a Bool certificate has been checked. -/
def atlasSameSupport {n : Nat} (A B : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ A ↔ i ∈ B

/-- Computable support agreement over the explicit finite vertex list. -/
def atlasSupportCheck {n : Nat} (A B : Finset (Fin n)) : Bool :=
  (List.finRange n).all (fun i => decide (i ∈ A ↔ i ∈ B))

theorem atlasSupportCheck_true_iff {n : Nat} (A B : Finset (Fin n)) :
    atlasSupportCheck A B = true ↔ atlasSameSupport A B := by
  rw [atlasSupportCheck, List.all_eq_true]
  constructor
  · intro h i
    exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro h i hi
    exact decide_eq_true (h i)

theorem atlasSameSupport.eq {n : Nat} {A B : Finset (Fin n)}
    (h : atlasSameSupport A B) : A = B := by
  ext i
  exact h i

/-- A recursive support search that can be evaluated by the kernel for a
finite list of packed mask candidates. -/
def atlasAnySupport {n : Nat} (M : Finset (Fin n)) :
    List (Finset (Fin n)) → Bool
  | [] => false
  | N :: rest => atlasSupportCheck M N || atlasAnySupport M rest

theorem atlasAnySupport_sound {n : Nat} (M : Finset (Fin n))
    (candidates : List (Finset (Fin n)))
    (h : atlasAnySupport M candidates = true) :
    ∃ N ∈ candidates, atlasSameSupport M N := by
  induction candidates with
  | nil => simp [atlasAnySupport] at h
  | cons N rest ih =>
      simp only [atlasAnySupport, Bool.or_eq_true] at h
      rcases h with hN | hRest
      · exact ⟨N, by simp, (atlasSupportCheck_true_iff M N).mp hN⟩
      · obtain ⟨P, hP, hSame⟩ := ih hRest
        exact ⟨P, by simp [hP], hSame⟩

/-- Boolean test that a candidate support is independent in a graph, evaluated
over the explicit vertex list. -/
def atlasIndependentCheck {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      !(decide (i ∈ M)) || !(decide (j ∈ M)) || decide (¬ G.Adj i j)

theorem atlasIndependentCheck_true_iff {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n)) :
    atlasIndependentCheck G M = true ↔ AtlasIndependentMask G M := by
  unfold atlasIndependentCheck
  constructor
  · intro h i hiM j hjM
    have hInner := (List.all_eq_true.mp h) i (List.mem_finRange i)
    have hPair := (List.all_eq_true.mp hInner) j (List.mem_finRange j)
    simp only [Bool.or_eq_true] at hPair
    rcases hPair with hSupport | hAdj
    · rcases hSupport with hI | hJ
      · simp [hiM] at hI
      · simp [hjM] at hJ
    · exact of_decide_eq_true hAdj
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hiM : i ∈ M
    · by_cases hjM : j ∈ M
      · have hAdj : ¬ G.Adj i j := h i hiM j hjM
        simp [hiM, hjM, hAdj]
      · simp [hjM]
    · simp [hiM]

/-- A computable parent-level certificate: every independent support among all
subsets of `Fin n` agrees extensionally with one listed candidate. -/
def atlasParentCoverageCheck {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n))) : Bool :=
  (atlasListSubsets (List.finRange n)).all fun M =>
    if atlasIndependentCheck G M then atlasAnySupport M candidates else true

theorem atlasParentCoverageCheck_sound {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n)))
    (hCheck : atlasParentCoverageCheck G candidates = true) :
    ∀ M : Finset (Fin n), AtlasIndependentMask G M →
      ∃ N ∈ candidates, M = N := by
  intro M hM
  have hMEnum : M ∈ atlasListSubsets (List.finRange n) := atlasFinset_mem_listSubsets M
  have hAt := (List.all_eq_true.mp hCheck) M hMEnum
  have hInd : atlasIndependentCheck G M = true :=
    (atlasIndependentCheck_true_iff G M).mpr hM
  rw [hInd] at hAt
  obtain ⟨N, hN, hSame⟩ := atlasAnySupport_sound M candidates hAt
  exact ⟨N, hN, atlasSameSupport.eq hSame⟩

/-- Little-endian integer encoding of a finite label mask. -/
def atlasFinsetCode {n : Nat} (M : Finset (Fin n)) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i ∈ M))).toNat

@[simp] theorem atlasFinsetCode_testBit {n : Nat} (M : Finset (Fin n))
    (i : Fin n) : (atlasFinsetCode M).testBit i.val = decide (i ∈ M) := by
  rw [atlasFinsetCode, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  simp [i.isLt]

theorem atlasFinsetCode_lt {n : Nat} (M : Finset (Fin n)) : atlasFinsetCode M < 2 ^ n := by
  simpa [atlasFinsetCode] using
    (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i ∈ M))).isLt

theorem atlasMaskOfNat_finsetCode {n : Nat} (M : Finset (Fin n)) :
    atlasMaskOfNat n (atlasFinsetCode M) = M := by
  ext i
  simp [atlasMaskOfNat, atlasFinsetCode_testBit]

/-- Faster packed counterpart to `atlasParentCoverageCheck`; it ranges over
integer codes instead of recursively constructing every Finset. -/
def atlasParentRangeCoverageCheck {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n))) : Bool :=
  (List.range (2 ^ n)).all fun code =>
    if atlasIndependentCheck G (atlasMaskOfNat n code) then
      atlasAnySupport (atlasMaskOfNat n code) candidates else true

theorem atlasParentRangeCoverageCheck_sound {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n)))
    (hCheck : atlasParentRangeCoverageCheck G candidates = true) :
    ∀ M : Finset (Fin n), AtlasIndependentMask G M →
      ∃ N ∈ candidates, M = N := by
  intro M hM
  let code := atlasFinsetCode M
  have hCode : code ∈ List.range (2 ^ n) := List.mem_range.mpr (atlasFinsetCode_lt M)
  have hAt := (List.all_eq_true.mp hCheck) code hCode
  have hMask : atlasMaskOfNat n code = M := atlasMaskOfNat_finsetCode M
  have hInd : atlasIndependentCheck G (atlasMaskOfNat n code) = true := by
    rw [hMask]
    exact (atlasIndependentCheck_true_iff G M).mpr hM
  rw [hInd] at hAt
  obtain ⟨N, hN, hSame⟩ := atlasAnySupport_sound (atlasMaskOfNat n code) candidates hAt
  have hSameM : atlasSameSupport M N := by
    intro i
    rw [← hMask]
    exact hSame i
  exact ⟨N, hN, atlasSameSupport.eq hSameM⟩

/-- Check that a forward/inverse permutation pair composes to the identity on
all labels below `N`. -/
def atlasPermutationCheck (N : Nat) (p inv : Array Nat) : Bool :=
  (List.finRange N).all fun i =>
    decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) &&
      decide (atlasPermAt N p (atlasPermAt N inv i.val) = i.val)

theorem atlasPermutationCheck_true {N : Nat} (_hN : 0 < N) (p inv : Array Nat)
    (hCheck : atlasPermutationCheck N p inv = true) :
    (∀ i : Fin N, atlasPermAt N inv (atlasPermAt N p i.val) = i.val) ∧
    (∀ i : Fin N, atlasPermAt N p (atlasPermAt N inv i.val) = i.val) := by
  unfold atlasPermutationCheck at hCheck
  constructor
  · intro i
    have hAt := (List.all_eq_true.mp hCheck) i (List.mem_finRange i)
    have hAnd : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) = true := by
      cases hFirst : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) <;>
        simp [hFirst] at hAt ⊢
    exact of_decide_eq_true hAnd
  · intro i
    have hAt := (List.all_eq_true.mp hCheck) i (List.mem_finRange i)
    have hAnd : decide (atlasPermAt N p (atlasPermAt N inv i.val) = i.val) = true := by
      cases hFirst : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) <;>
        simp [hFirst] at hAt ⊢
      exact hAt
    exact of_decide_eq_true hAnd

/-- Finite Boolean test for an insertion graph being isomorphic to a target
under the forward vertex permutation. -/
def atlasGraphIsoCheck {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (p : Array Nat) : Bool :=
  (List.finRange (n + 1)).all fun i =>
    (List.finRange (n + 1)).all fun j =>
      decide ((atlasInsertGraph G M).Adj i j ↔
        Q.Adj ⟨atlasPermAt (n + 1) p i.val, Nat.mod_lt _ (by omega)⟩
          ⟨atlasPermAt (n + 1) p j.val, Nat.mod_lt _ (by omega)⟩)

theorem atlasGraphIsoCheck_true {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (p inv : Array Nat) (hPerm : atlasPermutationCheck (n + 1) p inv = true)
    (hIso : atlasGraphIsoCheck G M Q p = true) :
    Nonempty (atlasInsertGraph G M ≃g Q) := by
  have hN : 0 < n + 1 := Nat.zero_lt_succ n
  obtain ⟨hLeft, hRight⟩ := atlasPermutationCheck_true hN p inv hPerm
  let e := atlasArrayEquiv (N := n + 1) hN p inv hLeft hRight
  have hRel : ∀ i j : Fin (n + 1),
      (atlasInsertGraph G M).Adj i j ↔ Q.Adj (e i) (e j) := by
    intro i j
    have hI := (List.all_eq_true.mp hIso) i (List.mem_finRange i)
    have hIJ := (List.all_eq_true.mp hI) j (List.mem_finRange j)
    have hProp := of_decide_eq_true hIJ
    simpa [e, atlasArrayEquiv, atlasPermAt] using hProp
  exact ⟨{ toEquiv := e, map_rel_iff' := by intro i j; exact (hRel i j).symm }⟩

/-- Read a mask and child index from a packed insertion row. -/
def atlasPackedMask (row : Array Nat) : Nat := row[0]?.getD 0
def atlasPackedChild (row : Array Nat) : Nat := row[1]?.getD 0

/-- Read the forward and inverse permutations after the two scalar fields. -/
def atlasPackedPerm (n : Nat) (row : Array Nat) : Array Nat :=
  (List.finRange (n + 1)).toArray.map fun i => row[(i.val + 2)]?.getD 0

def atlasPackedInv (n : Nat) (row : Array Nat) : Array Nat :=
  (List.finRange (n + 1)).toArray.map fun i => row[(i.val + n + 3)]?.getD 0

def atlasPackedMaskSet (n : Nat) (row : Array Nat) : Finset (Fin n) :=
  atlasMaskOfNat n (atlasPackedMask row)

/-- Row-level permutation and isomorphism checker. The caller supplies the
target graph selected by the packed child index. -/
def atlasPackedRowCheck {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (row : Array Nat) : Bool :=
  atlasPermutationCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row) &&
    atlasGraphIsoCheck G M Q (atlasPackedPerm n row)

theorem atlasPackedRowCheck_sound {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (row : Array Nat)
    (hCheck : atlasPackedRowCheck G M Q row = true) :
    Nonempty (atlasInsertGraph G M ≃g Q) := by
  have hPerm : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
      (atlasPackedInv n row) = true := by
    cases hp : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
        (atlasPackedInv n row) <;> simp [atlasPackedRowCheck, hp] at hCheck ⊢
  have hIso : atlasGraphIsoCheck G M Q (atlasPackedPerm n row) = true := by
    have h := hCheck
    simp [atlasPackedRowCheck, hPerm] at h
    exact h
  exact atlasGraphIsoCheck_true G M Q (atlasPackedPerm n row)
    (atlasPackedInv n row) hPerm hIso

theorem atlasListForall_of_mem {α : Type*} {P : α → Prop} {l : List α}
    (hAll : List.Forall P l) {a : α} (ha : a ∈ l) : P a := by
  exact (List.forall_iff_forall_mem.mp hAll) a ha

/-- Assemble a per-parent insertion cover from packed rows, their checked
mask coverage, row-level isomorphism checks, and target-list membership. -/
theorem atlasPackedParentInsertionCover {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (rows : List (Array Nat))
    (nextReps : List (SimpleGraph (Fin (n + 1))))
    (target : Array Nat → SimpleGraph (Fin (n + 1)))
    (targetDec : ∀ row, DecidableRel (target row).Adj)
    (hTarget : ∀ row ∈ rows, target row ∈ nextReps)
    (hCoverage : atlasParentRangeCoverageCheck G (rows.map (atlasPackedMaskSet n)) = true)
    (hRows : List.Forall
      (fun row => (letI := targetDec row
        atlasPackedRowCheck G (atlasPackedMaskSet n row) (target row) row = true))
      rows) :
    ∀ M : Finset (Fin n), AtlasIndependentMask G M →
      ∃ Q, Q ∈ nextReps ∧ Nonempty (insertLastGraph G M ≃g Q) := by
  intro M hM
  obtain ⟨N, hN, hSame⟩ :=
    atlasParentRangeCoverageCheck_sound G (rows.map (atlasPackedMaskSet n)) hCoverage M hM
  obtain ⟨row, hRow, hRowMask⟩ := List.mem_map.mp hN
  have hMRow : M = atlasPackedMaskSet n row := hSame.trans hRowMask.symm
  have hRowCheck := atlasListForall_of_mem hRows hRow
  letI := targetDec row
  have hIso := atlasPackedRowCheck_sound G (atlasPackedMaskSet n row) (target row) row hRowCheck
  rw [← hMRow] at hIso
  refine ⟨target row, hTarget row hRow, ?_⟩
  exact ⟨(atlasInsertGraphIso G M).symm.trans hIso.some⟩

/-- Raw bit selected by a row table, with missing fields interpreted as zero. -/
def atlasRowBit (rows : Array Nat) (i j : Nat) : Bool :=
  (rows[i]?.getD 0).testBit j

/-- The direct, symmetric-table adjacency bit for a decoded graph row table. -/
def atlasRawGraphAdj (rows : Array Nat) (i j : Nat) : Bool :=
  decide (i ≠ j) && atlasRowBit rows i j

/-- Insertion adjacency bit read directly from parent rows and the new-neighbor
mask. Inputs range over the old labels and the appended last label `n`. -/
def atlasRawInsertAdj (n : Nat) (parentRows : Array Nat) (mask i j : Nat) : Bool :=
  if i < n then
    if j < n then decide (i ≠ j) && atlasRowBit parentRows i j
    else mask.testBit i
  else if j < n then mask.testBit j else false

def atlasRowsSymmetricCheck (n : Nat) (rows : Array Nat) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      decide (atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val)

theorem atlasRowsSymmetricCheck_true {n : Nat} (rows : Array Nat)
    (h : atlasRowsSymmetricCheck n rows = true) :
    ∀ i j : Fin n, atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val := by
  unfold atlasRowsSymmetricCheck at h
  intro i j
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hij := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact of_decide_eq_true hij

def atlasPermutationBoundsCheck (N : Nat) (p inv : Array Nat) : Bool :=
  (List.finRange N).all fun i =>
    decide (p[i.val]?.getD 0 < N) && decide (inv[i.val]?.getD 0 < N)

theorem atlasBoolAndLeft {a b : Bool} (h : a && b = true) : a = true := by
  cases a with
  | false => simp at h
  | true => rfl

theorem atlasBoolAndRight {a b : Bool} (h : a && b = true) : b = true := by
  cases a with
  | false => simp at h
  | true => simpa using h

def atlasPackedNatAdjCheck (n : Nat) (parentRows childRows row : Array Nat) : Bool :=
  (List.finRange (n + 1)).all fun i =>
    (List.finRange (n + 1)).all fun j =>
      decide (atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
        atlasRawGraphAdj childRows
          (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
          (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val))

def atlasPackedNatSymCheck (n : Nat) (parentRows childRows : Array Nat) : Bool :=
  atlasRowsSymmetricCheck n parentRows && atlasRowsSymmetricCheck (n + 1) childRows

def atlasPackedNatPermCheck (n : Nat) (row : Array Nat) : Bool :=
  atlasPermutationBoundsCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row) &&
    atlasPermutationCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row)

/-- All insertion-row checks, evaluated on raw adjacency arrays. -/
def atlasPackedNatIsoCheck (n : Nat) (parentRows childRows row : Array Nat) : Bool :=
  atlasPackedNatSymCheck n parentRows childRows &&
    (atlasPackedNatPermCheck n row && atlasPackedNatAdjCheck n parentRows childRows row)

theorem atlasGraphOfRows_rawAdj {n : Nat} (rows : Array Nat)
    (hSym : ∀ i j : Fin n, atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val)
    (i j : Fin n) :
    (atlasGraphOfRows rows).Adj i j ↔ atlasRawGraphAdj rows i.val j.val = true := by
  change i ≠ j ∧
    (atlasRowBit rows i.val j.val = true ∨ atlasRowBit rows j.val i.val = true) ↔ _
  simp [atlasRawGraphAdj, hSym i j, Fin.ext_iff]

theorem atlasInsertGraph_rawAdj {n : Nat} (parentRows : Array Nat) (mask : Nat)
    (hSym : ∀ i j : Fin n, atlasRowBit parentRows i.val j.val =
      atlasRowBit parentRows j.val i.val) (i j : Fin (n + 1)) :
    (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows) (atlasMaskOfNat n mask)).Adj i j ↔
      atlasRawInsertAdj n parentRows mask i.val j.val = true := by
  cases i using Fin.lastCases with
  | last =>
      cases j using Fin.lastCases <;>
        simp [atlasInsertGraph, atlasLastAdj, atlasMaskOfNat, atlasRawInsertAdj]
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          simp [atlasInsertGraph, atlasLastAdj, atlasMaskOfNat, atlasRawInsertAdj]
      | cast j =>
          simp [atlasInsertGraph, atlasLastAdj, atlasGraphOfRows, atlasRawInsertAdj,
            atlasRowBit, Fin.ext_iff]
          intro _ hbit
          have hSym' := hSym i j
          change (parentRows[i.val]?.getD 0).testBit j.val =
            (parentRows[j.val]?.getD 0).testBit i.val at hSym'
          rw [← hSym'] at hbit
          exact hbit

theorem atlasPackedNatIsoCheck_sound {n : Nat} (parentRows childRows row : Array Nat)
    (hCheck : atlasPackedNatIsoCheck n parentRows childRows row = true) :
    Nonempty (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows)
      (atlasMaskOfNat n (atlasPackedMask row)) ≃g
      atlasGraphOfRows (n := n + 1) childRows) := by
  have hTop : (atlasPackedNatSymCheck n parentRows childRows &&
      (atlasPackedNatPermCheck n row && atlasPackedNatAdjCheck n parentRows childRows row)) = true := by
    change atlasPackedNatIsoCheck n parentRows childRows row = true
    exact hCheck
  have hSymPair : atlasPackedNatSymCheck n parentRows childRows = true := by
    cases hs : atlasPackedNatSymCheck n parentRows childRows <;> simp [hs] at hTop ⊢
  have hTail : (atlasPackedNatPermCheck n row &&
      atlasPackedNatAdjCheck n parentRows childRows row) = true := by
    cases hs : atlasPackedNatSymCheck n parentRows childRows with
    | false => simp [hs] at hTop
    | true => simpa [hs] using hTop
  have hPermPair : atlasPackedNatPermCheck n row = true := by
    cases hp : atlasPackedNatPermCheck n row <;> simp [hp] at hTail ⊢
  have hAdj : atlasPackedNatAdjCheck n parentRows childRows row = true := by
    cases hp : atlasPackedNatPermCheck n row with
    | false => simp [hp] at hTail
    | true => simpa [hp] using hTail
  have hSymPair' : (atlasRowsSymmetricCheck n parentRows &&
      atlasRowsSymmetricCheck (n + 1) childRows) = true := by
    simpa [atlasPackedNatSymCheck] using hSymPair
  have hSymParent : atlasRowsSymmetricCheck n parentRows = true := by
    cases hp : atlasRowsSymmetricCheck n parentRows <;> simp [hp] at hSymPair' ⊢
  have hSymChild : atlasRowsSymmetricCheck (n + 1) childRows = true := by
    cases hp : atlasRowsSymmetricCheck (n + 1) childRows with
    | false => simp [hp] at hSymPair'
    | true => simpa [hp] using hSymPair'
  have hPerm : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
      (atlasPackedInv n row) = true := by
    cases hp : atlasPermutationBoundsCheck (n + 1) (atlasPackedPerm n row)
        (atlasPackedInv n row) with
    | false => simp [atlasPackedNatPermCheck, hp] at hPermPair
    | true => simpa [atlasPackedNatPermCheck, hp] using hPermPair
  have hSymP := atlasRowsSymmetricCheck_true parentRows hSymParent
  have hSymQ := atlasRowsSymmetricCheck_true childRows hSymChild
  have hAdjRows := hAdj
  change ((List.finRange (n + 1)).all (fun i =>
      (List.finRange (n + 1)).all (fun j =>
        decide (atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
          atlasRawGraphAdj childRows
            (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
            (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val))))) = true at hAdjRows
  have hAdjAll : ∀ i j : Fin (n + 1),
      atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
        atlasRawGraphAdj childRows
          (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
          (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val) := by
    intro i j
    have hI := (List.all_eq_true.mp hAdjRows) i (List.mem_finRange i)
    have hIJ := (List.all_eq_true.mp hI) j (List.mem_finRange j)
    exact of_decide_eq_true hIJ
  have hN : 0 < n + 1 := Nat.zero_lt_succ n
  obtain ⟨hLeft, hRight⟩ := atlasPermutationCheck_true hN
    (atlasPackedPerm n row) (atlasPackedInv n row) hPerm
  let e := atlasArrayEquiv (N := n + 1) hN (atlasPackedPerm n row)
    (atlasPackedInv n row) hLeft hRight
  have hRel : ∀ i j : Fin (n + 1),
      (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows)
        (atlasMaskOfNat n (atlasPackedMask row))).Adj i j ↔
      (atlasGraphOfRows (n := n + 1) childRows).Adj (e i) (e j) := by
    intro i j
    have hSource := atlasInsertGraph_rawAdj parentRows (atlasPackedMask row) hSymP i j
    have hTarget := atlasGraphOfRows_rawAdj (n := n + 1) childRows hSymQ (e i) (e j)
    have hEq := hAdjAll i j
    have hPermI : (e i).val = atlasPermAt (n + 1) (atlasPackedPerm n row) i.val := rfl
    have hPermJ : (e j).val = atlasPermAt (n + 1) (atlasPackedPerm n row) j.val := rfl
    rw [hPermI, hPermJ] at hTarget
    constructor
    · intro hs
      apply hTarget.mpr
      rw [← hEq]
      exact hSource.mp hs
    · intro ht
      apply hSource.mpr
      rw [hEq]
      exact hTarget.mp ht
  exact ⟨{ toEquiv := e, map_rel_iff' := by intro i j; exact (hRel i j).symm }⟩

/-- Assemble an insertion cover from the raw Nat-bit checker. This avoids
rechecking a graph-level adjacency predicate after `atlasPackedNatIsoCheck`
has certified the numeric row table and permutation. -/
theorem atlasPackedNatParentInsertionCover {n : Nat} (parentRows : Array Nat)
    (rows : List (Array Nat))
    (nextReps : List (SimpleGraph (Fin (n + 1))))
    (targetRows : Array Nat → Array Nat)
    (hTarget : ∀ row ∈ rows,
      atlasGraphOfRows (targetRows row) ∈ nextReps)
    (hCoverage : atlasParentRangeCoverageCheck
      (atlasGraphOfRows (n := n) parentRows)
      (rows.map (atlasPackedMaskSet n)) = true)
    (hRows : List.Forall
      (fun row => atlasPackedNatIsoCheck n parentRows (targetRows row) row = true)
      rows) :
    ∀ M : Finset (Fin n),
      AtlasIndependentMask (atlasGraphOfRows (n := n) parentRows) M →
      ∃ Q, Q ∈ nextReps ∧ Nonempty
        (insertLastGraph (atlasGraphOfRows (n := n) parentRows) M ≃g Q) := by
  intro M hM
  obtain ⟨N, hN, hSame⟩ := atlasParentRangeCoverageCheck_sound
    (atlasGraphOfRows (n := n) parentRows) (rows.map (atlasPackedMaskSet n))
    hCoverage M hM
  obtain ⟨row, hRow, hRowMask⟩ := List.mem_map.mp hN
  have hMRow : M = atlasPackedMaskSet n row := hSame.trans hRowMask.symm
  have hRaw := atlasListForall_of_mem hRows hRow
  have hIso := atlasPackedNatIsoCheck_sound parentRows (targetRows row) row hRaw
  have hMRow' : M = atlasMaskOfNat n (atlasPackedMask row) := hMRow
  rw [← hMRow'] at hIso
  refine ⟨atlasGraphOfRows (targetRows row), hTarget row hRow, ?_⟩
  exact ⟨(atlasInsertGraphIso (atlasGraphOfRows (n := n) parentRows) M).symm.trans
    hIso.some⟩

end Erdos151.Order67
