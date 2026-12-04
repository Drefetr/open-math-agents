import Order67TriangleFreeAtlasEight
import Order67TriangleFreeAtlasEightLevel2
import Order67TriangleFreeAtlasEightInsert1

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos151.Order67

def atlasEightGraph2 (i : Fin 2) : SimpleGraph (Fin 2) :=
  atlasGraphOfRows (atlasLevel2Rows[i.val]?.getD #[])

def atlasEightReps2 : List (SimpleGraph (Fin 2)) :=
  (List.finRange 2).map atlasEightGraph2

instance (i : Fin 2) : DecidableRel (atlasEightGraph2 i).Adj := by
  dsimp [atlasEightGraph2]
  infer_instance

def atlasEightParent1Rows : List (Array Nat) :=
  (atlasLevel1Insertions[0]?.getD #[]).toList

def atlasEightParent1Target (row : Array Nat) : SimpleGraph (Fin 2) :=
  atlasEightGraph2 ⟨atlasPackedChild row % 2, by omega⟩

instance (row : Array Nat) : DecidableRel (atlasEightParent1Target row).Adj := by
  dsimp [atlasEightParent1Target, atlasEightGraph2]
  infer_instance

theorem atlasEightParent1Insert :
    ∀ M : Finset (Fin 1), AtlasIndependentMask (atlasEightGraph1 0) M →
      ∃ Q, Q ∈ atlasEightReps2 ∧
        Nonempty (insertLastGraph (atlasEightGraph1 0) M ≃g Q) := by
  have hTarget : ∀ row ∈ atlasEightParent1Rows,
      atlasEightParent1Target row ∈ atlasEightReps2 := by
    intro row hrow
    exact List.mem_map.mpr ⟨⟨atlasPackedChild row % 2, by omega⟩,
      List.mem_finRange _, rfl⟩
  have hCoverage : atlasParentRangeCoverageCheck (atlasEightGraph1 0)
      (atlasEightParent1Rows.map (atlasPackedMaskSet 1)) = true := by
    decide +kernel
  have hRows : List.Forall
      (fun row => atlasPackedRowCheck (atlasEightGraph1 0)
        (atlasPackedMaskSet 1 row) (atlasEightParent1Target row) row = true)
      atlasEightParent1Rows := by
    rw [List.forall_iff_forall_mem]
    intro row hrow
    simp [atlasEightParent1Rows, atlasLevel1Insertions,
      atlasLevel1InsertionsPart0] at hrow
    rcases hrow with hrow | hrow <;> subst row <;> decide +kernel
  exact atlasPackedParentInsertionCover (atlasEightGraph1 0)
    atlasEightParent1Rows atlasEightReps2 atlasEightParent1Target
    (fun row => by
      dsimp [atlasEightParent1Target, atlasEightGraph2]
      infer_instance) hTarget hCoverage hRows

theorem atlasEightStep1InsertCover :
    ∀ R, R ∈ atlasEightReps1 → ∀ M : Finset (Fin 1),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps2 ∧ Nonempty (insertLastGraph R M ≃g Q) := by
  intro R hR M hM
  have hEq' : atlasEightGraph1 0 = R := by simpa [atlasEightReps1] using hR
  subst R
  exact atlasEightParent1Insert M hM

theorem atlasEightCover2 (G : SimpleGraph (Fin 2)) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps2 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps1 atlasEightReps2
    atlasEightCover1 atlasEightStep1InsertCover G hG

end Erdos151.Order67
