import Order67TriangleFreeAtlasEight
import Order67TriangleFreeAtlasEightStep1
import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightBase
import Order67TriangleFreeAtlasEightLevel2
import Order67TriangleFreeAtlasEightLevel3
import Order67TriangleFreeAtlasEightLevel4
import Order67TriangleFreeAtlasEightLevel5
import Order67TriangleFreeAtlasEightLevel6
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasEightInsert2
import Order67TriangleFreeAtlasEightInsert3
import Order67TriangleFreeAtlasEightInsert4
import Order67TriangleFreeAtlasEightInsert5
import Order67TriangleFreeAtlasEightInsert6
import Order67TriangleFreeAtlasEightInsert7
import AtlasRawStep2Smoke
import AtlasRawStep3All
import AtlasRawStep4All
import AtlasRawStep5All
import AtlasRawStep6Chunk0
import AtlasRawStep6Chunk8
import AtlasRawStep6Chunk11
import AtlasRawStep6Chunk14
import AtlasRawStep6Chunk17
import AtlasRawStep6Chunk20
import AtlasRawStep6Chunk23
import AtlasRawStep6Chunk26
import AtlasRawStep6Chunk29
import AtlasRawStep6Chunk32
import AtlasRawStep6Chunk35
import AtlasRawStep7Parent0
import AtlasRawStep7Chunk1
import AtlasRawStep7Chunk2
import AtlasRawStep7Chunk3
import AtlasRawStep7Chunk5
import AtlasRawStep7Chunk7
import AtlasRawStep7Chunk10
import AtlasRawStep7Chunk12
import AtlasRawStep7Chunk14
import AtlasRawStep7Chunk17
import AtlasRawStep7Chunk20
import AtlasRawStep7Chunk23
import AtlasRawStep7Chunk27
import AtlasRawStep7Chunk30
import AtlasRawStep7Chunk34
import AtlasRawStep7Chunk37
import AtlasRawStep7Chunk41
import AtlasRawStep7Chunk44
import AtlasRawStep7Chunk49
import AtlasRawStep7Chunk53
import AtlasRawStep7Chunk58
import AtlasRawStep7Chunk62
import AtlasRawStep7Chunk66
import AtlasRawStep7Chunk70
import AtlasRawStep7Chunk74
import AtlasRawStep7Chunk79
import AtlasRawStep7Chunk82
import AtlasRawStep7Chunk86
import AtlasRawStep7Chunk91
import AtlasRawStep7Chunk96
import AtlasRawStep7Chunk99
import AtlasRawStep7Chunk102
import AtlasCoverageStep2All
import AtlasCoverageStep3All
import AtlasCoverageStep4All
import AtlasCoverageStep5All
import AtlasCoverageStep6All
import AtlasCoverageStep7Parents01
import AtlasCoverageStep7Chunk2
import AtlasCoverageStep7Chunk6
import AtlasCoverageStep7Chunk10
import AtlasCoverageStep7Chunk14
import AtlasCoverageStep7Chunk18
import AtlasCoverageStep7Chunk22
import AtlasCoverageStep7Chunk26
import AtlasCoverageStep7Chunk30
import AtlasCoverageStep7Chunk34
import AtlasCoverageStep7Chunk38
import AtlasCoverageStep7Chunk42
import AtlasCoverageStep7Chunk46
import AtlasCoverageStep7Chunk50
import AtlasCoverageStep7Chunk54
import AtlasCoverageStep7Chunk58
import AtlasCoverageStep7Chunk62
import AtlasCoverageStep7Chunk66
import AtlasCoverageStep7Chunk70
import AtlasCoverageStep7Chunk74
import AtlasCoverageStep7Chunk78
import AtlasCoverageStep7Chunk82
import AtlasCoverageStep7Chunk86
import AtlasCoverageStep7Chunk90
import AtlasCoverageStep7Chunk94
import AtlasCoverageStep7Chunk98
import AtlasCoverageStep7Chunk102

/-! Assemble the checked numeric insertion rows into a complete atlas on
eight vertices. Each proof chunk is generated from the public numeric
certificate and checked independently with `decide +kernel`. -/

namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def atlasGraphList {n m : Nat} (rows : Array (Array Nat)) :
    List (SimpleGraph (Fin n)) :=
  (List.finRange m).map fun i => atlasGraphOfRows (rows[i.val]?.getD #[])

theorem atlasGraphOfTarget_mem {n m : Nat} (rows : Array (Array Nat))
    (hm : 0 < m) (row : Array Nat) :
    atlasGraphOfRows (rows[(atlasPackedChild row) % m]?.getD #[]) ∈
      atlasGraphList (n := n) (m := m) rows := by
  let child : Fin m := ⟨(atlasPackedChild row) % m, Nat.mod_lt _ hm⟩
  exact List.mem_map.mpr ⟨child, List.mem_finRange _, by simp [atlasGraphList, child]⟩

theorem atlasFinRangeAllBool {m : Nat} (P : Fin m → Bool)
    (h : (List.finRange m).all P = true) (i : Fin m) : P i = true := by
  exact (List.all_eq_true.mp h) i (List.mem_finRange i)

theorem atlasFinRangeArrayRows {m : Nat} {α : Type*}
    (rows : Array (Array α)) (P : Fin m → α → Bool)
    (h : (List.finRange m).all (fun i =>
      (rows[i.val]?.getD #[]).all (P i)) = true) (i : Fin m) :
    List.Forall (fun row => P i row = true)
      ((rows[i.val]?.getD #[]).toList) := by
  have hAt := (List.all_eq_true.mp h) i (List.mem_finRange i)
  rw [List.forall_iff_forall_mem]
  intro row hrow
  exact (Array.all_eq_true_iff_forall_mem.mp hAt) row (by simpa using hrow)

theorem atlasRangeAllBool {count : Nat} (start : Nat) (P : Nat → Bool)
    (h : (List.range count).all (fun j => P (j + start)) = true)
    (p : Nat) (hlo : start ≤ p) (hhi : p < start + count) : P p = true := by
  let j := p - start
  have hj : j < count := by dsimp [j]; omega
  have hAt := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  have hEq : j + start = p := by dsimp [j]; omega
  simpa [hEq] using hAt

theorem atlasRangeArrayRows {count : Nat} {α : Type*}
    (rows : Array (Array α)) (start : Nat) (P : Nat → α → Bool)
    (h : (List.range count).all (fun j =>
      (rows[j + start]?.getD #[]).all (fun row => P (j + start) row)) = true)
    (p : Nat) (hlo : start ≤ p) (hhi : p < start + count) :
    List.Forall (fun row => P p row = true)
      ((rows[p]?.getD #[]).toList) := by
  let j := p - start
  have hj : j < count := by dsimp [j]; omega
  have hAt := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  have hEq : j + start = p := by dsimp [j]; omega
  rw [List.forall_iff_forall_mem]
  intro row hrow
  have hMem : row ∈ (rows[p]?.getD #[]) := by simpa using hrow
  have hChunkMem : row ∈ (rows[j + start]?.getD #[]) := by simpa [hEq] using hMem
  have hRow := (Array.all_eq_true_iff_forall_mem.mp hAt) row hChunkMem
  simpa [hEq] using hRow

/-- Combine a parent table's checked mask coverage and checked raw rows into
one insertion cover. -/
theorem atlasAllParentInsertionCover {n N M : Nat}
    (sourceRows : Array (Array Nat)) (insertions : Array (Array (Array Nat)) )
    (targetRows : Array (Array Nat))
    (hCoverage : ∀ i : Fin N,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := n) (sourceRows[i.val]?.getD #[]))
        (((insertions[i.val]?.getD #[]).toList).map (atlasPackedMaskSet n)) = true)
    (hRawRows : ∀ i : Fin N, List.Forall
      (fun row => atlasPackedNatIsoCheck n (sourceRows[i.val]?.getD #[])
        (targetRows[(atlasPackedChild row) % M]?.getD #[]) row = true)
      ((insertions[i.val]?.getD #[]).toList))
    (hm : 0 < M) :
    ∀ R, R ∈ atlasGraphList (n := n) (m := N) sourceRows →
      ∀ mask : Finset (Fin n), AtlasIndependentMask R mask →
        ∃ Q, Q ∈ atlasGraphList (n := n + 1) (m := M) targetRows ∧
          Nonempty (insertLastGraph R mask ≃g Q) := by
  intro R hR mask hMask
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
  exact atlasPackedNatParentInsertionCover
    (sourceRows[i.val]?.getD #[]) ((insertions[i.val]?.getD #[]).toList)
    (atlasGraphList (n := n + 1) (m := M) targetRows)
    (fun row => targetRows[(atlasPackedChild row) % M]?.getD #[])
    (by intro row _; exact atlasGraphOfTarget_mem targetRows hm row)
    (hCoverage i) (hRawRows i) mask hMask

/-- Build the insertion-cover interface directly from the checked per-parent
Boolean coverage and row tables. -/
theorem atlasAllParentInsertionCoverOfChecks {n N M : Nat}
    (sourceRows : Array (Array Nat)) (insertions : Array (Array (Array Nat)))
    (targetRows : Array (Array Nat))
    (hCoverage : ∀ i : Fin N,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := n) (sourceRows[i.val]?.getD #[]))
        (((insertions[i.val]?.getD #[]).toList).map (atlasPackedMaskSet n)) = true)
    (hRaw : ∀ i : Fin N,
      (insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck n (sourceRows[i.val]?.getD #[])
          (targetRows[(atlasPackedChild row) % M]?.getD #[]) row) = true)
    (hm : 0 < M) :
    ∀ R, R ∈ atlasGraphList (n := n) (m := N) sourceRows →
      ∀ mask : Finset (Fin n), AtlasIndependentMask R mask →
        ∃ Q, Q ∈ atlasGraphList (n := n + 1) (m := M) targetRows ∧
          Nonempty (insertLastGraph R mask ≃g Q) := by
  apply atlasAllParentInsertionCover sourceRows insertions targetRows hCoverage
  intro i
  rw [List.forall_iff_forall_mem]
  intro row hrow
  have hmem : row ∈ insertions[i.val]?.getD #[] := by simpa using hrow
  exact (Array.all_eq_true_iff_forall_mem.mp (hRaw i)) row hmem
  exact hm

def atlasEightReps3 : List (SimpleGraph (Fin 3)) :=
  atlasGraphList (n := 3) (m := 3) atlasLevel3Rows

theorem atlasEightInsertCover2 :
    ∀ R, R ∈ atlasEightReps2 → ∀ M : Finset (Fin 2),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps3 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 2,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 2) (atlasLevel2Rows[i.val]?.getD #[]))
        (((atlasLevel2Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 2)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 2) (atlasLevel2Rows[j.val]?.getD #[]))
        (((atlasLevel2Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 2))) rawCoverageStep2AllChecks_true i
  have hRawRows : ∀ i : Fin 2, List.Forall
      (fun row => atlasPackedNatIsoCheck 2
        (atlasLevel2Rows[i.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row = true)
      ((atlasLevel2Insertions[i.val]?.getD #[]).toList) := by
    intro i
    exact atlasFinRangeArrayRows atlasLevel2Insertions
      (fun j row => atlasPackedNatIsoCheck 2
        (atlasLevel2Rows[j.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row)
      rawLevel2ParentChecks_true i
  have hCover := atlasAllParentInsertionCover atlasLevel2Rows
    atlasLevel2Insertions atlasLevel3Rows hCoverage hRawRows (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 2) (m := 2) atlasLevel2Rows := by
    simpa [atlasEightReps2, atlasEightGraph2, atlasGraphList] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps3] using hQ, hIso⟩

theorem atlasEightCover3 (G : SimpleGraph (Fin 3))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps3 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps2 atlasEightReps3
    atlasEightCover2 atlasEightInsertCover2 G hG

def atlasEightReps4 : List (SimpleGraph (Fin 4)) :=
  atlasGraphList (n := 4) (m := 7) atlasLevel4Rows

theorem atlasEightInsertCover3 :
    ∀ R, R ∈ atlasEightReps3 → ∀ M : Finset (Fin 3),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps4 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 3,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 3) (atlasLevel3Rows[i.val]?.getD #[]))
        (((atlasLevel3Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 3)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 3) (atlasLevel3Rows[j.val]?.getD #[]))
        (((atlasLevel3Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 3))) rawCoverageStep3AllChecks_true i
  have hRaw : ∀ i : Fin 3,
      (atlasLevel3Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 3 (atlasLevel3Rows[i.val]?.getD #[])
          (atlasLevel4Rows[(atlasPackedChild row) % 7]?.getD #[]) row) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      (atlasLevel3Insertions[j.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 3 (atlasLevel3Rows[j.val]?.getD #[])
          (atlasLevel4Rows[(atlasPackedChild row) % 7]?.getD #[]) row))
      rawLevel3AllChecks_true i
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel3Rows
    atlasLevel3Insertions atlasLevel4Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 3) (m := 3) atlasLevel3Rows := by
    simpa [atlasEightReps3] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps4] using hQ, hIso⟩

theorem atlasEightCover4 (G : SimpleGraph (Fin 4))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps4 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps3 atlasEightReps4
    atlasEightCover3 atlasEightInsertCover3 G hG

def atlasEightReps5 : List (SimpleGraph (Fin 5)) :=
  atlasGraphList (n := 5) (m := 14) atlasLevel5Rows

theorem atlasEightInsertCover4 :
    ∀ R, R ∈ atlasEightReps4 → ∀ M : Finset (Fin 4),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps5 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 7,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[]))
        (((atlasLevel4Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 4)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 4) (atlasLevel4Rows[j.val]?.getD #[]))
        (((atlasLevel4Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 4))) rawCoverageStep4AllChecks_true i
  have hRaw : ∀ i : Fin 7,
      (atlasLevel4Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 4 (atlasLevel4Rows[i.val]?.getD #[])
          (atlasLevel5Rows[(atlasPackedChild row) % 14]?.getD #[]) row) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      (atlasLevel4Insertions[j.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 4 (atlasLevel4Rows[j.val]?.getD #[])
          (atlasLevel5Rows[(atlasPackedChild row) % 14]?.getD #[]) row))
      rawLevel4AllChecks_true i
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel4Rows
    atlasLevel4Insertions atlasLevel5Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 4) (m := 7) atlasLevel4Rows := by
    simpa [atlasEightReps4] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps5] using hQ, hIso⟩

theorem atlasEightCover5 (G : SimpleGraph (Fin 5))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps5 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps4 atlasEightReps5
    atlasEightCover4 atlasEightInsertCover4 G hG

def atlasEightReps6 : List (SimpleGraph (Fin 6)) :=
  atlasGraphList (n := 6) (m := 38) atlasLevel6Rows

theorem atlasEightInsertCover5 :
    ∀ R, R ∈ atlasEightReps5 → ∀ M : Finset (Fin 5),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps6 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 14,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))
        (((atlasLevel5Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 5)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 5) (atlasLevel5Rows[j.val]?.getD #[]))
        (((atlasLevel5Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 5))) rawCoverageStep5AllChecks_true i
  have hRaw : ∀ i : Fin 14,
      (atlasLevel5Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 5 (atlasLevel5Rows[i.val]?.getD #[])
          (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      (atlasLevel5Insertions[j.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 5 (atlasLevel5Rows[j.val]?.getD #[])
          (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row))
      rawLevel5AllChecks_true i
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel5Rows
    atlasLevel5Insertions atlasLevel6Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 5) (m := 14) atlasLevel5Rows := by
    simpa [atlasEightReps5] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps6] using hQ, hIso⟩

theorem atlasEightCover6 (G : SimpleGraph (Fin 6))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps6 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps5 atlasEightReps6
    atlasEightCover5 atlasEightInsertCover5 G hG

def atlasEightReps7 : List (SimpleGraph (Fin 7)) :=
  atlasGraphList (n := 7) (m := 107) atlasLevel7Rows

theorem atlasEightInsertCover6 :
    ∀ R, R ∈ atlasEightReps6 → ∀ M : Finset (Fin 6),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps7 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 38,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))
        (((atlasLevel6Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 6)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 6) (atlasLevel6Rows[j.val]?.getD #[]))
        (((atlasLevel6Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 6))) rawCoverageStep6AllChecks_true i
  have hRaw : ∀ i : Fin 38,
      (atlasLevel6Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 6 (atlasLevel6Rows[i.val]?.getD #[])
          (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row) = true := by
    intro i
    by_cases h0 : i.val < 8
    ·
      exact atlasRangeAllBool (start := 0) (count := 8)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk0Checks] using rawLevel6Chunk0Checks_true)
        i.val (by omega) (by omega)
    by_cases h8 : i.val < 11
    ·
      exact atlasRangeAllBool (start := 8) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk8Checks] using rawLevel6Chunk8Checks_true)
        i.val (by omega) (by omega)
    by_cases h11 : i.val < 14
    ·
      exact atlasRangeAllBool (start := 11) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk11Checks] using rawLevel6Chunk11Checks_true)
        i.val (by omega) (by omega)
    by_cases h14 : i.val < 17
    ·
      exact atlasRangeAllBool (start := 14) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk14Checks] using rawLevel6Chunk14Checks_true)
        i.val (by omega) (by omega)
    by_cases h17 : i.val < 20
    ·
      exact atlasRangeAllBool (start := 17) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk17Checks] using rawLevel6Chunk17Checks_true)
        i.val (by omega) (by omega)
    by_cases h20 : i.val < 23
    ·
      exact atlasRangeAllBool (start := 20) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk20Checks] using rawLevel6Chunk20Checks_true)
        i.val (by omega) (by omega)
    by_cases h23 : i.val < 26
    ·
      exact atlasRangeAllBool (start := 23) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk23Checks] using rawLevel6Chunk23Checks_true)
        i.val (by omega) (by omega)
    by_cases h26 : i.val < 29
    ·
      exact atlasRangeAllBool (start := 26) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk26Checks] using rawLevel6Chunk26Checks_true)
        i.val (by omega) (by omega)
    by_cases h29 : i.val < 32
    ·
      exact atlasRangeAllBool (start := 29) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk29Checks] using rawLevel6Chunk29Checks_true)
        i.val (by omega) (by omega)
    by_cases h32 : i.val < 35
    ·
      exact atlasRangeAllBool (start := 32) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk32Checks] using rawLevel6Chunk32Checks_true)
        i.val (by omega) (by omega)
    ·
      exact atlasRangeAllBool (start := 35) (count := 3)
        (fun p => (atlasLevel6Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 6 (atlasLevel6Rows[p]?.getD #[])
            (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row))
        (by simpa [rawLevel6Chunk35Checks] using rawLevel6Chunk35Checks_true)
        i.val (by omega) (by omega)
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel6Rows
    atlasLevel6Insertions atlasLevel7Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 6) (m := 38) atlasLevel6Rows := by
    simpa [atlasEightReps6] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps7] using hQ, hIso⟩

theorem atlasEightCover7 (G : SimpleGraph (Fin 7))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps7 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps6 atlasEightReps7
    atlasEightCover6 atlasEightInsertCover6 G hG

def atlasEightReps8 : List (SimpleGraph (Fin 8)) :=
  atlasGraphList (n := 8) (m := 410) atlasLevel8Rows

theorem atlasEightInsertCover7 :
    ∀ R, R ∈ atlasEightReps7 → ∀ M : Finset (Fin 7),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps8 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 107,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[]))
        (((atlasLevel7Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 7)) = true := by
    intro i
    by_cases h2 : i.val < 2
    ·
      exact atlasRangeAllBool (start := 0) (count := 2)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawLevel7Parents01Coverage] using rawLevel7Parents01Coverage_true)
        i.val (by omega) (by omega)
    by_cases h6 : i.val < 6
    ·
      exact atlasRangeAllBool (start := 2) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk2] using rawCoverageStep7Chunk2_true)
        i.val (by omega) (by omega)
    by_cases h10 : i.val < 10
    ·
      exact atlasRangeAllBool (start := 6) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk6] using rawCoverageStep7Chunk6_true)
        i.val (by omega) (by omega)
    by_cases h14 : i.val < 14
    ·
      exact atlasRangeAllBool (start := 10) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk10] using rawCoverageStep7Chunk10_true)
        i.val (by omega) (by omega)
    by_cases h18 : i.val < 18
    ·
      exact atlasRangeAllBool (start := 14) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk14] using rawCoverageStep7Chunk14_true)
        i.val (by omega) (by omega)
    by_cases h22 : i.val < 22
    ·
      exact atlasRangeAllBool (start := 18) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk18] using rawCoverageStep7Chunk18_true)
        i.val (by omega) (by omega)
    by_cases h26 : i.val < 26
    ·
      exact atlasRangeAllBool (start := 22) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk22] using rawCoverageStep7Chunk22_true)
        i.val (by omega) (by omega)
    by_cases h30 : i.val < 30
    ·
      exact atlasRangeAllBool (start := 26) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk26] using rawCoverageStep7Chunk26_true)
        i.val (by omega) (by omega)
    by_cases h34 : i.val < 34
    ·
      exact atlasRangeAllBool (start := 30) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk30] using rawCoverageStep7Chunk30_true)
        i.val (by omega) (by omega)
    by_cases h38 : i.val < 38
    ·
      exact atlasRangeAllBool (start := 34) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk34] using rawCoverageStep7Chunk34_true)
        i.val (by omega) (by omega)
    by_cases h42 : i.val < 42
    ·
      exact atlasRangeAllBool (start := 38) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk38] using rawCoverageStep7Chunk38_true)
        i.val (by omega) (by omega)
    by_cases h46 : i.val < 46
    ·
      exact atlasRangeAllBool (start := 42) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk42] using rawCoverageStep7Chunk42_true)
        i.val (by omega) (by omega)
    by_cases h50 : i.val < 50
    ·
      exact atlasRangeAllBool (start := 46) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk46] using rawCoverageStep7Chunk46_true)
        i.val (by omega) (by omega)
    by_cases h54 : i.val < 54
    ·
      exact atlasRangeAllBool (start := 50) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk50] using rawCoverageStep7Chunk50_true)
        i.val (by omega) (by omega)
    by_cases h58 : i.val < 58
    ·
      exact atlasRangeAllBool (start := 54) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk54] using rawCoverageStep7Chunk54_true)
        i.val (by omega) (by omega)
    by_cases h62 : i.val < 62
    ·
      exact atlasRangeAllBool (start := 58) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk58] using rawCoverageStep7Chunk58_true)
        i.val (by omega) (by omega)
    by_cases h66 : i.val < 66
    ·
      exact atlasRangeAllBool (start := 62) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk62] using rawCoverageStep7Chunk62_true)
        i.val (by omega) (by omega)
    by_cases h70 : i.val < 70
    ·
      exact atlasRangeAllBool (start := 66) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk66] using rawCoverageStep7Chunk66_true)
        i.val (by omega) (by omega)
    by_cases h74 : i.val < 74
    ·
      exact atlasRangeAllBool (start := 70) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk70] using rawCoverageStep7Chunk70_true)
        i.val (by omega) (by omega)
    by_cases h78 : i.val < 78
    ·
      exact atlasRangeAllBool (start := 74) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk74] using rawCoverageStep7Chunk74_true)
        i.val (by omega) (by omega)
    by_cases h82 : i.val < 82
    ·
      exact atlasRangeAllBool (start := 78) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk78] using rawCoverageStep7Chunk78_true)
        i.val (by omega) (by omega)
    by_cases h86 : i.val < 86
    ·
      exact atlasRangeAllBool (start := 82) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk82] using rawCoverageStep7Chunk82_true)
        i.val (by omega) (by omega)
    by_cases h90 : i.val < 90
    ·
      exact atlasRangeAllBool (start := 86) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk86] using rawCoverageStep7Chunk86_true)
        i.val (by omega) (by omega)
    by_cases h94 : i.val < 94
    ·
      exact atlasRangeAllBool (start := 90) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk90] using rawCoverageStep7Chunk90_true)
        i.val (by omega) (by omega)
    by_cases h98 : i.val < 98
    ·
      exact atlasRangeAllBool (start := 94) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk94] using rawCoverageStep7Chunk94_true)
        i.val (by omega) (by omega)
    by_cases h102 : i.val < 102
    ·
      exact atlasRangeAllBool (start := 98) (count := 4)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk98] using rawCoverageStep7Chunk98_true)
        i.val (by omega) (by omega)
    ·
      exact atlasRangeAllBool (start := 102) (count := 5)
        (fun p => atlasParentRangeCoverageCheck
          (atlasGraphOfRows (n := 7) (atlasLevel7Rows[p]?.getD #[]))
          (((atlasLevel7Insertions[p]?.getD #[]).toList).map (atlasPackedMaskSet 7)))
        (by simpa [rawCoverageStep7Chunk102] using rawCoverageStep7Chunk102_true)
        i.val (by omega) (by omega)
  have hRaw : ∀ i : Fin 107,
      (atlasLevel7Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 7 (atlasLevel7Rows[i.val]?.getD #[])
          (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row) = true := by
    intro i
    by_cases h1 : i.val < 1
    · have hi : i.val = 0 := by omega
      simpa [rawLevel7Parent0Checks, hi] using rawLevel7Parent0Checks_true
    by_cases h2 : i.val < 2
    ·
      exact atlasRangeAllBool (start := 1) (count := 1)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk1Checks] using rawLevel7Chunk1Checks_true)
        i.val (by omega) (by omega)
    by_cases h3 : i.val < 3
    ·
      exact atlasRangeAllBool (start := 2) (count := 1)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk2Checks] using rawLevel7Chunk2Checks_true)
        i.val (by omega) (by omega)
    by_cases h5 : i.val < 5
    ·
      exact atlasRangeAllBool (start := 3) (count := 2)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk3Checks] using rawLevel7Chunk3Checks_true)
        i.val (by omega) (by omega)
    by_cases h7 : i.val < 7
    ·
      exact atlasRangeAllBool (start := 5) (count := 2)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk5Checks] using rawLevel7Chunk5Checks_true)
        i.val (by omega) (by omega)
    by_cases h10 : i.val < 10
    ·
      exact atlasRangeAllBool (start := 7) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk7Checks] using rawLevel7Chunk7Checks_true)
        i.val (by omega) (by omega)
    by_cases h12 : i.val < 12
    ·
      exact atlasRangeAllBool (start := 10) (count := 2)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk10Checks] using rawLevel7Chunk10Checks_true)
        i.val (by omega) (by omega)
    by_cases h14 : i.val < 14
    ·
      exact atlasRangeAllBool (start := 12) (count := 2)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk12Checks] using rawLevel7Chunk12Checks_true)
        i.val (by omega) (by omega)
    by_cases h17 : i.val < 17
    ·
      exact atlasRangeAllBool (start := 14) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk14Checks] using rawLevel7Chunk14Checks_true)
        i.val (by omega) (by omega)
    by_cases h20 : i.val < 20
    ·
      exact atlasRangeAllBool (start := 17) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk17Checks] using rawLevel7Chunk17Checks_true)
        i.val (by omega) (by omega)
    by_cases h23 : i.val < 23
    ·
      exact atlasRangeAllBool (start := 20) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk20Checks] using rawLevel7Chunk20Checks_true)
        i.val (by omega) (by omega)
    by_cases h27 : i.val < 27
    ·
      exact atlasRangeAllBool (start := 23) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk23Checks] using rawLevel7Chunk23Checks_true)
        i.val (by omega) (by omega)
    by_cases h30 : i.val < 30
    ·
      exact atlasRangeAllBool (start := 27) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk27Checks] using rawLevel7Chunk27Checks_true)
        i.val (by omega) (by omega)
    by_cases h34 : i.val < 34
    ·
      exact atlasRangeAllBool (start := 30) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk30Checks] using rawLevel7Chunk30Checks_true)
        i.val (by omega) (by omega)
    by_cases h37 : i.val < 37
    ·
      exact atlasRangeAllBool (start := 34) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk34Checks] using rawLevel7Chunk34Checks_true)
        i.val (by omega) (by omega)
    by_cases h41 : i.val < 41
    ·
      exact atlasRangeAllBool (start := 37) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk37Checks] using rawLevel7Chunk37Checks_true)
        i.val (by omega) (by omega)
    by_cases h44 : i.val < 44
    ·
      exact atlasRangeAllBool (start := 41) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk41Checks] using rawLevel7Chunk41Checks_true)
        i.val (by omega) (by omega)
    by_cases h49 : i.val < 49
    ·
      exact atlasRangeAllBool (start := 44) (count := 5)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk44Checks] using rawLevel7Chunk44Checks_true)
        i.val (by omega) (by omega)
    by_cases h53 : i.val < 53
    ·
      exact atlasRangeAllBool (start := 49) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk49Checks] using rawLevel7Chunk49Checks_true)
        i.val (by omega) (by omega)
    by_cases h58 : i.val < 58
    ·
      exact atlasRangeAllBool (start := 53) (count := 5)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk53Checks] using rawLevel7Chunk53Checks_true)
        i.val (by omega) (by omega)
    by_cases h62 : i.val < 62
    ·
      exact atlasRangeAllBool (start := 58) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk58Checks] using rawLevel7Chunk58Checks_true)
        i.val (by omega) (by omega)
    by_cases h66 : i.val < 66
    ·
      exact atlasRangeAllBool (start := 62) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk62Checks] using rawLevel7Chunk62Checks_true)
        i.val (by omega) (by omega)
    by_cases h70 : i.val < 70
    ·
      exact atlasRangeAllBool (start := 66) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk66Checks] using rawLevel7Chunk66Checks_true)
        i.val (by omega) (by omega)
    by_cases h74 : i.val < 74
    ·
      exact atlasRangeAllBool (start := 70) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk70Checks] using rawLevel7Chunk70Checks_true)
        i.val (by omega) (by omega)
    by_cases h79 : i.val < 79
    ·
      exact atlasRangeAllBool (start := 74) (count := 5)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk74Checks] using rawLevel7Chunk74Checks_true)
        i.val (by omega) (by omega)
    by_cases h82 : i.val < 82
    ·
      exact atlasRangeAllBool (start := 79) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk79Checks] using rawLevel7Chunk79Checks_true)
        i.val (by omega) (by omega)
    by_cases h86 : i.val < 86
    ·
      exact atlasRangeAllBool (start := 82) (count := 4)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk82Checks] using rawLevel7Chunk82Checks_true)
        i.val (by omega) (by omega)
    by_cases h91 : i.val < 91
    ·
      exact atlasRangeAllBool (start := 86) (count := 5)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk86Checks] using rawLevel7Chunk86Checks_true)
        i.val (by omega) (by omega)
    by_cases h96 : i.val < 96
    ·
      exact atlasRangeAllBool (start := 91) (count := 5)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk91Checks] using rawLevel7Chunk91Checks_true)
        i.val (by omega) (by omega)
    by_cases h99 : i.val < 99
    ·
      exact atlasRangeAllBool (start := 96) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk96Checks] using rawLevel7Chunk96Checks_true)
        i.val (by omega) (by omega)
    by_cases h102 : i.val < 102
    ·
      exact atlasRangeAllBool (start := 99) (count := 3)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk99Checks] using rawLevel7Chunk99Checks_true)
        i.val (by omega) (by omega)
    ·
      exact atlasRangeAllBool (start := 102) (count := 5)
        (fun p => (atlasLevel7Insertions[p]?.getD #[]).all (fun row =>
          atlasPackedNatIsoCheck 7 (atlasLevel7Rows[p]?.getD #[])
            (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row))
        (by simpa [rawLevel7Chunk102Checks] using rawLevel7Chunk102Checks_true)
        i.val (by omega) (by omega)
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel7Rows
    atlasLevel7Insertions atlasLevel8Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 7) (m := 107) atlasLevel7Rows := by
    simpa [atlasEightReps7] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps8] using hQ, hIso⟩

theorem atlasEightCover8 (G : SimpleGraph (Fin 8))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps8 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps7 atlasEightReps8
    atlasEightCover7 atlasEightInsertCover7 G hG

def atlasGraphAt (i : Fin 410) : SimpleGraph (Fin 8) :=
  atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[])

/-- Every triangle-free simple graph on eight vertices is isomorphic to one of
the 410 certificate representatives. -/
theorem every_triangle_free_fin8_is_atlas_representative
    (G : SimpleGraph (Fin 8)) (hG : AtlasTriangleFree G) :
    ∃ i : Fin 410, Nonempty (G ≃g atlasGraphAt i) := by
  obtain ⟨Q, hQ, hIso⟩ := atlasEightCover8 G hG
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  exact ⟨i, by simpa [atlasGraphAt] using hIso⟩

end Erdos151.Order67
