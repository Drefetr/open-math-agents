import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel0
import Order67TriangleFreeAtlasEightLevel1
import Order67TriangleFreeAtlasEightInsert0

/-! First checked transition of the generated triangle-free atlas. This file
also serves as the template for the per-parent Array checker at later levels. -/

namespace Erdos151.Order67

def atlasEightGraph0 (i : Fin 1) : SimpleGraph (Fin 0) :=
  atlasGraphOfRows (atlasLevel0Rows[i.val]?.getD #[])

def atlasEightGraph1 (i : Fin 1) : SimpleGraph (Fin 1) :=
  atlasGraphOfRows (atlasLevel1Rows[i.val]?.getD #[])

instance (i : Fin 1) : DecidableRel (atlasEightGraph0 i).Adj := by
  dsimp [atlasEightGraph0]
  infer_instance

instance (i : Fin 1) : DecidableRel (atlasEightGraph1 i).Adj := by
  dsimp [atlasEightGraph1]
  infer_instance

def atlasEightReps0 : List (SimpleGraph (Fin 0)) :=
  (List.finRange 1).map atlasEightGraph0

def atlasEightReps1 : List (SimpleGraph (Fin 1)) :=
  (List.finRange 1).map atlasEightGraph1

def atlasEightParent0Rows : List (Array Nat) :=
  (atlasLevel0Insertions[0]?.getD #[]).toList

def atlasEightParent0Target (row : Array Nat) : SimpleGraph (Fin 1) :=
  atlasEightGraph1 ⟨atlasPackedChild row % 1, by omega⟩

instance (row : Array Nat) : DecidableRel (atlasEightParent0Target row).Adj := by
  dsimp [atlasEightParent0Target, atlasEightGraph1]
  infer_instance

set_option maxHeartbeats 0 in
theorem atlasEightParent0Insert :
    ∀ M : Finset (Fin 0), AtlasIndependentMask (atlasEightGraph0 0) M →
      ∃ Q, Q ∈ atlasEightReps1 ∧
        Nonempty (insertLastGraph (atlasEightGraph0 0) M ≃g Q) := by
  have hTarget : ∀ row ∈ atlasEightParent0Rows,
      atlasEightParent0Target row ∈ atlasEightReps1 := by
    intro row hrow
    exact List.mem_map.mpr ⟨⟨atlasPackedChild row % 1, by omega⟩,
      List.mem_finRange _, rfl⟩
  have hCoverage : atlasParentRangeCoverageCheck (atlasEightGraph0 0)
      (atlasEightParent0Rows.map (atlasPackedMaskSet 0)) = true := by
    decide +kernel
  have hRows : List.Forall
      (fun row => atlasPackedRowCheck (atlasEightGraph0 0)
        (atlasPackedMaskSet 0 row) (atlasEightParent0Target row) row = true)
      atlasEightParent0Rows := by
    rw [List.forall_iff_forall_mem]
    intro row hrow
    simp [atlasEightParent0Rows, atlasLevel0Insertions,
      atlasLevel0InsertionsPart0] at hrow
    subst row
    decide +kernel
  exact atlasPackedParentInsertionCover (atlasEightGraph0 0)
    atlasEightParent0Rows atlasEightReps1 atlasEightParent0Target
    (fun row => by
      dsimp [atlasEightParent0Target, atlasEightGraph1]
      infer_instance) hTarget hCoverage hRows

theorem atlasEightBase0 (B : SimpleGraph (Fin 0)) (hB : AtlasTriangleFree B) :
    ∃ R, R ∈ atlasEightReps0 ∧ Nonempty (B ≃g R) := by
  let R := atlasEightGraph0 0
  have hIso : B ≃g R := by
    refine { toEquiv := Equiv.refl _, map_rel_iff' := ?_ }
    intro i j
    exact Fin.elim0 i
  refine ⟨R, ?_, ⟨hIso⟩⟩
  exact List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩

theorem atlasEightInsertCover0 :
    ∀ R, R ∈ atlasEightReps0 → ∀ M : Finset (Fin 0),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps1 ∧ Nonempty (insertLastGraph R M ≃g Q) := by
  intro R hR M hM
  have hEq' : atlasEightGraph0 0 = R := by simpa [atlasEightReps0] using hR
  have hEq : R = atlasEightGraph0 0 := hEq'.symm
  subst R
  exact atlasEightParent0Insert M hM

theorem atlasEightCover1 (G : SimpleGraph (Fin 1)) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps1 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps0 atlasEightReps1
    atlasEightBase0 atlasEightInsertCover0 G hG

end Erdos151.Order67
