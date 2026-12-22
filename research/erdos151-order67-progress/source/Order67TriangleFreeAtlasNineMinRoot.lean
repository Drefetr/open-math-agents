import Order67TriangleFreeAtlasNinePacked
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Replay only rooted insertions whose ninth vertex has minimum degree. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def atlasNineReplayDegree (parent code : Nat) (a : Fin 9) : Nat :=
  ((List.finRange 9).filter fun b => a != b && atlasNineInsertionAdj parent code a.val b.val).length

open Classical in
theorem atlasNineReplayDegree_eq {G : SimpleGraph (Fin 8)} {parent : Nat}
    (hParent : AtlasNineWordAgrees G parent) (code : Nat) (a : Fin 9) :
    atlasNineReplayDegree parent code a = Nat.card ↥((insertLastGraph G (atlasMaskOfNat 8 code)).neighborSet a) := by
  let J := atlasInsertGraph G (atlasMaskOfNat 8 code)
  let neighbors := (List.finRange 9).filter fun b => a != b && atlasNineInsertionAdj parent code a.val b.val
  have hNodup : neighbors.Nodup := (List.nodup_finRange 9).filter _
  have hSet : neighbors.toFinset = J.neighborFinset a := by
    ext b
    have hAdj := atlasNineInsertionAdj_sound hParent code a b
    simp only [neighbors, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, mem_neighborFinset]
    exact hAdj.symm
  change neighbors.length = _
  rw [← List.toFinset_card_of_nodup hNodup, hSet, J.card_neighborFinset_eq_degree]
  rw [← J.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((atlasInsertGraphIso G (atlasMaskOfNat 8 code)).mapNeighborSet a)

def atlasNineReplayRejectRoot (parent code packed : Nat) : Bool :=
  let a : Fin 8 := ⟨(packed - 64) % 8, Nat.mod_lt _ (by decide)⟩
  decide (atlasNineReplayDegree parent code a.castSucc < atlasNineReplayDegree parent code (Fin.last 8))

open Classical in
theorem atlasNineReplayRejectRoot_sound {G : SimpleGraph (Fin 8)} {parent code packed : Nat}
    (hParent : AtlasNineWordAgrees G parent)
    (hReject : atlasNineReplayRejectRoot parent code packed = true) :
    ¬ AtlasLastMinimumDegree (insertLastGraph G (atlasMaskOfNat 8 code)) := by
  intro hMin
  let a : Fin 8 := ⟨(packed - 64) % 8, Nat.mod_lt _ (by decide)⟩
  have hLt : atlasNineReplayDegree parent code a.castSucc < atlasNineReplayDegree parent code (Fin.last 8) :=
    of_decide_eq_true hReject
  rw [atlasNineReplayDegree_eq hParent, atlasNineReplayDegree_eq hParent] at hLt
  exact (not_lt_of_ge (hMin a.castSucc)) hLt

def atlasNineMinReplayRecord (targetWord : Nat → Nat) (parent code : Nat) (record : Nat × Nat) : Bool :=
  if 64 ≤ record.1 ∧ record.1 < 128 then atlasNineReplayRejectRoot parent code record.1
  else atlasNineReplayRecord targetWord parent code record

def atlasNineMinReplayBlock (targetWord : Nat → Nat) (parent start : Nat)
    (records : Array (Nat × Nat)) : Bool :=
  (List.range records.size).all fun k =>
    atlasNineMinReplayRecord targetWord parent (start + k) (records[k]?.getD (0, 0))

theorem atlasNineMinReplayBlock_cover {targetWord : Nat → Nat} {parent start : Nat}
    {records : Array (Nat × Nat)} (hCheck : atlasNineMinReplayBlock targetWord parent start records = true)
    {code : Nat} (hStart : start ≤ code) (hEnd : code < start + records.size) :
    ∃ record, atlasNineMinReplayRecord targetWord parent code record = true := by
  let k := code - start
  have hMem : k ∈ List.range records.size := List.mem_range.mpr (by dsimp [k]; omega)
  have hAt := (List.all_eq_true.mp hCheck) k hMem
  exact ⟨records[k]?.getD (0, 0), by rwa [show start + k = code by dsimp [k]; omega] at hAt⟩

def AtlasNineMinimumParentCover (parent : Nat) : Prop :=
  ∀ mask : Finset (Fin 8),
    AtlasIndependentMask (atlasGraphOfRows (atlasNineParentRows parent)) mask →
    AtlasLastMinimumDegree (insertLastGraph (atlasGraphOfRows (atlasNineParentRows parent)) mask) →
    ∃ Q, Q ∈ atlasNineReps ∧
      Nonempty (insertLastGraph (atlasGraphOfRows (atlasNineParentRows parent)) mask ≃g Q)

theorem atlasNineMinimumParentCover_of_replay (targetWord : Nat → Nat) (parent word : Nat)
    (hWord : AtlasNineWordAgrees (atlasGraphOfRows (n := 8) (atlasNineParentRows parent)) word)
    (hTarget : ∀ i : Fin 1897, AtlasNineWordAgrees (atlasGraphAtNine i) (targetWord i.val))
    (hReplay : ∀ code < 256, ∃ record, atlasNineMinReplayRecord targetWord word code record = true) :
    AtlasNineMinimumParentCover parent := by
  intro mask hIndep hMin
  let code := atlasFinsetCode mask
  have hDecoded : atlasMaskOfNat 8 code = mask := atlasMaskOfNat_finsetCode mask
  obtain ⟨⟨packed, childWord⟩, hRecord⟩ := hReplay code (atlasFinsetCode_lt mask)
  by_cases hReject : 64 ≤ packed ∧ packed < 128
  · have hCheck : atlasNineReplayRejectRoot word code packed = true := by
      simpa only [atlasNineMinReplayRecord, if_pos hReject] using hRecord
    exact (atlasNineReplayRejectRoot_sound hWord hCheck (hDecoded.symm ▸ hMin)).elim
  have hOriginal : atlasNineReplayRecord targetWord word code (packed, childWord) = true := by
    simpa only [atlasNineMinReplayRecord, if_neg hReject] using hRecord
  by_cases hInvalid : packed < 256
  · have hCheck : atlasNineInvalidMaskCheck word code packed = true := by
      simpa only [atlasNineReplayRecord, if_pos hInvalid] using hOriginal
    exact (atlasNineMaskHasEdge_incompatible hWord (atlasNineInvalidMaskCheck_sound hCheck)
      (hDecoded.symm ▸ hIndep)).elim
  · have hChecked : ((targetWord (atlasNineRecordedChild packed).val == childWord) &&
        atlasNinePackedIsoCheck word code childWord (atlasNineRecordedForward packed)
          (atlasNineRecordedInverse packed)) = true := by
      simpa only [atlasNineReplayRecord, if_neg hInvalid] using hOriginal
    obtain ⟨hChild, hIso⟩ := Bool.and_eq_true_iff.mp hChecked
    let i := atlasNineRecordedChild packed
    have hTargetWord : targetWord i.val = childWord := beq_iff_eq.mp hChild
    have hChildWord : AtlasNineWordAgrees (atlasGraphAtNine i) childWord := hTargetWord ▸ hTarget i
    have hGraphIso := atlasNinePackedIsoCheck_sound hWord hChildWord hIso
    rw [hDecoded] at hGraphIso
    exact ⟨atlasGraphAtNine i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hGraphIso⟩

#print axioms atlasNineMinimumParentCover_of_replay

end Erdos151.Order67
