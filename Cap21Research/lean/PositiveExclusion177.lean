import PositiveCases
import PositiveBlocks177
import PositiveOff0_0
import PositiveOff1_0
import PositiveOff2_0
import PositiveOff3_0
import PositiveOff4_0
import PositiveOff5_0
import PositiveOff6_0
import PositiveOff7_0
import PositiveOff8_0
import PositiveOff9_0
import PositiveOff10_0
import PositiveOff11_0
import PositiveOff12_0
import PositiveOff13_0
import PositiveOff14_0
import PositiveTag0_0
import PositiveTag1_0
import PositiveTag2_0
import PositiveTag3_0
import PositiveTag4_0
import PositiveTag5_0
import PositiveTag6_0
import PositiveTag7_0
import PositiveTag8_0
import PositiveTag9_0
import PositiveTag10_0
import PositiveTag11_0
import PositiveTag12_0
import PositiveTag13_0
import PositiveTag14_0
import PositiveStay0_0
import PositiveStay1_0
import PositiveStay2_0
import PositiveStay3_0
import PositiveStay4_0
import PositiveStay5_0
import PositiveStay6_0
import PositiveStay7_0
import PositiveStay8_0
import PositiveStay9_0
import PositiveStay10_0
import PositiveStay11_0
import PositiveStay12_0
import PositiveStay13_0
import PositiveStay14_0
import PositiveDel0_0
import PositiveDel0_1
import PositiveDel0_2
import PositiveDel1_0
import PositiveDel1_1
import PositiveDel1_2
import PositiveDel2_0
import PositiveDel2_1
import PositiveDel2_2
import PositiveDel3_0
import PositiveDel3_1
import PositiveDel3_2
import PositiveDel4_0
import PositiveDel4_1
import PositiveDel4_2
import PositiveDel5_0
import PositiveDel5_1
import PositiveDel5_2
import PositiveDel6_0
import PositiveDel6_1
import PositiveDel6_2
import PositiveDel7_0
import PositiveDel7_1
import PositiveDel7_2
import PositiveDel8_0
import PositiveDel8_1
import PositiveDel8_2
import PositiveDel9_0
import PositiveDel9_1
import PositiveDel9_2
import PositiveDel10_0
import PositiveDel10_1
import PositiveDel10_2
import PositiveDel11_0
import PositiveDel11_1
import PositiveDel11_2
import PositiveDel12_0
import PositiveDel12_1
import PositiveDel12_2
import PositiveDel13_0
import PositiveDel13_1
import PositiveDel13_2
import PositiveDel14_0
import PositiveDel14_1
import PositiveDel14_2

/-! Assemble the fifteen finite plans. Each component theorem checks
    its own slice of the row domain by kernel reduction. -/
namespace Erdos151.Cap21.Limit.PositiveScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open LiveCell

set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem certified0 : Certified c0 := by
  refine ⟨linesOK.1,idleLines.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p0.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_0_0,off_0_1,off_0_2,off_0_3,off_0_4,off_0_5,
      off_0_6,off_0_7,off_0_8,off_0_9,off_0_10,off_0_11,
      off_0_12,off_0_13,off_0_14,off_0_15,off_0_16,off_0_17,
      off_0_18,off_0_19,off_0_20,off_0_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p0.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_0_8,del_0_9,del_0_10,del_0_11,del_0_12,del_0_13,
      del_0_14,del_0_15,del_0_16,del_0_17,del_0_18,del_0_19,
      del_0_20,del_0_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c0.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_0_8,tag_0_9,tag_0_10,tag_0_11,tag_0_12,tag_0_13,
      tag_0_14,tag_0_15,tag_0_16,tag_0_17,tag_0_18,tag_0_19,
      tag_0_20,tag_0_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c0.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_0_8,stay_0_9,stay_0_10,stay_0_11,stay_0_12,stay_0_13,
      stay_0_14,stay_0_15,stay_0_16,stay_0_17,stay_0_18,stay_0_19,
      stay_0_20,stay_0_21,by simp⟩

theorem certified1 : Certified c1 := by
  refine ⟨linesOK.2.1,idleLines.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p1.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_1_0,off_1_1,off_1_2,off_1_3,off_1_4,off_1_5,
      off_1_6,off_1_7,off_1_8,off_1_9,off_1_10,off_1_11,
      off_1_12,off_1_13,off_1_14,off_1_15,off_1_16,off_1_17,
      off_1_18,off_1_19,off_1_20,off_1_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p1.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_1_8,del_1_9,del_1_10,del_1_11,del_1_12,del_1_13,
      del_1_14,del_1_15,del_1_16,del_1_17,del_1_18,del_1_19,
      del_1_20,del_1_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c1.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_1_8,tag_1_9,tag_1_10,tag_1_11,tag_1_12,tag_1_13,
      tag_1_14,tag_1_15,tag_1_16,tag_1_17,tag_1_18,tag_1_19,
      tag_1_20,tag_1_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c1.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_1_8,stay_1_9,stay_1_10,stay_1_11,stay_1_12,stay_1_13,
      stay_1_14,stay_1_15,stay_1_16,stay_1_17,stay_1_18,stay_1_19,
      stay_1_20,stay_1_21,by simp⟩

theorem certified2 : Certified c2 := by
  refine ⟨linesOK.2.2.1,idleLines.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p2.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_2_0,off_2_1,off_2_2,off_2_3,off_2_4,off_2_5,
      off_2_6,off_2_7,off_2_8,off_2_9,off_2_10,off_2_11,
      off_2_12,off_2_13,off_2_14,off_2_15,off_2_16,off_2_17,
      off_2_18,off_2_19,off_2_20,off_2_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p2.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_2_8,del_2_9,del_2_10,del_2_11,del_2_12,del_2_13,
      del_2_14,del_2_15,del_2_16,del_2_17,del_2_18,del_2_19,
      del_2_20,del_2_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c2.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_2_8,tag_2_9,tag_2_10,tag_2_11,tag_2_12,tag_2_13,
      tag_2_14,tag_2_15,tag_2_16,tag_2_17,tag_2_18,tag_2_19,
      tag_2_20,tag_2_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c2.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_2_8,stay_2_9,stay_2_10,stay_2_11,stay_2_12,stay_2_13,
      stay_2_14,stay_2_15,stay_2_16,stay_2_17,stay_2_18,stay_2_19,
      stay_2_20,stay_2_21,by simp⟩

theorem certified3 : Certified c3 := by
  refine ⟨linesOK.2.2.2.1,idleLines.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p3.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_3_0,off_3_1,off_3_2,off_3_3,off_3_4,off_3_5,
      off_3_6,off_3_7,off_3_8,off_3_9,off_3_10,off_3_11,
      off_3_12,off_3_13,off_3_14,off_3_15,off_3_16,off_3_17,
      off_3_18,off_3_19,off_3_20,off_3_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p3.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_3_8,del_3_9,del_3_10,del_3_11,del_3_12,del_3_13,
      del_3_14,del_3_15,del_3_16,del_3_17,del_3_18,del_3_19,
      del_3_20,del_3_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c3.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_3_8,tag_3_9,tag_3_10,tag_3_11,tag_3_12,tag_3_13,
      tag_3_14,tag_3_15,tag_3_16,tag_3_17,tag_3_18,tag_3_19,
      tag_3_20,tag_3_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c3.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_3_8,stay_3_9,stay_3_10,stay_3_11,stay_3_12,stay_3_13,
      stay_3_14,stay_3_15,stay_3_16,stay_3_17,stay_3_18,stay_3_19,
      stay_3_20,stay_3_21,by simp⟩

theorem certified4 : Certified c4 := by
  refine ⟨linesOK.2.2.2.2.1,idleLines.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p4.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_4_0,off_4_1,off_4_2,off_4_3,off_4_4,off_4_5,
      off_4_6,off_4_7,off_4_8,off_4_9,off_4_10,off_4_11,
      off_4_12,off_4_13,off_4_14,off_4_15,off_4_16,off_4_17,
      off_4_18,off_4_19,off_4_20,off_4_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p4.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_4_8,del_4_9,del_4_10,del_4_11,del_4_12,del_4_13,
      del_4_14,del_4_15,del_4_16,del_4_17,del_4_18,del_4_19,
      del_4_20,del_4_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c4.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_4_8,tag_4_9,tag_4_10,tag_4_11,tag_4_12,tag_4_13,
      tag_4_14,tag_4_15,tag_4_16,tag_4_17,tag_4_18,tag_4_19,
      tag_4_20,tag_4_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c4.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_4_8,stay_4_9,stay_4_10,stay_4_11,stay_4_12,stay_4_13,
      stay_4_14,stay_4_15,stay_4_16,stay_4_17,stay_4_18,stay_4_19,
      stay_4_20,stay_4_21,by simp⟩

theorem certified5 : Certified c5 := by
  refine ⟨linesOK.2.2.2.2.2.1,idleLines.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p5.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_5_0,off_5_1,off_5_2,off_5_3,off_5_4,off_5_5,
      off_5_6,off_5_7,off_5_8,off_5_9,off_5_10,off_5_11,
      off_5_12,off_5_13,off_5_14,off_5_15,off_5_16,off_5_17,
      off_5_18,off_5_19,off_5_20,off_5_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p5.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_5_8,del_5_9,del_5_10,del_5_11,del_5_12,del_5_13,
      del_5_14,del_5_15,del_5_16,del_5_17,del_5_18,del_5_19,
      del_5_20,del_5_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c5.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_5_8,tag_5_9,tag_5_10,tag_5_11,tag_5_12,tag_5_13,
      tag_5_14,tag_5_15,tag_5_16,tag_5_17,tag_5_18,tag_5_19,
      tag_5_20,tag_5_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c5.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_5_8,stay_5_9,stay_5_10,stay_5_11,stay_5_12,stay_5_13,
      stay_5_14,stay_5_15,stay_5_16,stay_5_17,stay_5_18,stay_5_19,
      stay_5_20,stay_5_21,by simp⟩

theorem certified6 : Certified c6 := by
  refine ⟨linesOK.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p6.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_6_0,off_6_1,off_6_2,off_6_3,off_6_4,off_6_5,
      off_6_6,off_6_7,off_6_8,off_6_9,off_6_10,off_6_11,
      off_6_12,off_6_13,off_6_14,off_6_15,off_6_16,off_6_17,
      off_6_18,off_6_19,off_6_20,off_6_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p6.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_6_8,del_6_9,del_6_10,del_6_11,del_6_12,del_6_13,
      del_6_14,del_6_15,del_6_16,del_6_17,del_6_18,del_6_19,
      del_6_20,del_6_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c6.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_6_8,tag_6_9,tag_6_10,tag_6_11,tag_6_12,tag_6_13,
      tag_6_14,tag_6_15,tag_6_16,tag_6_17,tag_6_18,tag_6_19,
      tag_6_20,tag_6_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c6.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_6_8,stay_6_9,stay_6_10,stay_6_11,stay_6_12,stay_6_13,
      stay_6_14,stay_6_15,stay_6_16,stay_6_17,stay_6_18,stay_6_19,
      stay_6_20,stay_6_21,by simp⟩

theorem certified7 : Certified c7 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p7.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_7_0,off_7_1,off_7_2,off_7_3,off_7_4,off_7_5,
      off_7_6,off_7_7,off_7_8,off_7_9,off_7_10,off_7_11,
      off_7_12,off_7_13,off_7_14,off_7_15,off_7_16,off_7_17,
      off_7_18,off_7_19,off_7_20,off_7_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p7.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_7_8,del_7_9,del_7_10,del_7_11,del_7_12,del_7_13,
      del_7_14,del_7_15,del_7_16,del_7_17,del_7_18,del_7_19,
      del_7_20,del_7_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c7.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_7_8,tag_7_9,tag_7_10,tag_7_11,tag_7_12,tag_7_13,
      tag_7_14,tag_7_15,tag_7_16,tag_7_17,tag_7_18,tag_7_19,
      tag_7_20,tag_7_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c7.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_7_8,stay_7_9,stay_7_10,stay_7_11,stay_7_12,stay_7_13,
      stay_7_14,stay_7_15,stay_7_16,stay_7_17,stay_7_18,stay_7_19,
      stay_7_20,stay_7_21,by simp⟩

theorem certified8 : Certified c8 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p8.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_8_0,off_8_1,off_8_2,off_8_3,off_8_4,off_8_5,
      off_8_6,off_8_7,off_8_8,off_8_9,off_8_10,off_8_11,
      off_8_12,off_8_13,off_8_14,off_8_15,off_8_16,off_8_17,
      off_8_18,off_8_19,off_8_20,off_8_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p8.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_8_8,del_8_9,del_8_10,del_8_11,del_8_12,del_8_13,
      del_8_14,del_8_15,del_8_16,del_8_17,del_8_18,del_8_19,
      del_8_20,del_8_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c8.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_8_8,tag_8_9,tag_8_10,tag_8_11,tag_8_12,tag_8_13,
      tag_8_14,tag_8_15,tag_8_16,tag_8_17,tag_8_18,tag_8_19,
      tag_8_20,tag_8_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c8.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_8_8,stay_8_9,stay_8_10,stay_8_11,stay_8_12,stay_8_13,
      stay_8_14,stay_8_15,stay_8_16,stay_8_17,stay_8_18,stay_8_19,
      stay_8_20,stay_8_21,by simp⟩

theorem certified9 : Certified c9 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p9.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_9_0,off_9_1,off_9_2,off_9_3,off_9_4,off_9_5,
      off_9_6,off_9_7,off_9_8,off_9_9,off_9_10,off_9_11,
      off_9_12,off_9_13,off_9_14,off_9_15,off_9_16,off_9_17,
      off_9_18,off_9_19,off_9_20,off_9_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p9.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_9_8,del_9_9,del_9_10,del_9_11,del_9_12,del_9_13,
      del_9_14,del_9_15,del_9_16,del_9_17,del_9_18,del_9_19,
      del_9_20,del_9_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c9.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_9_8,tag_9_9,tag_9_10,tag_9_11,tag_9_12,tag_9_13,
      tag_9_14,tag_9_15,tag_9_16,tag_9_17,tag_9_18,tag_9_19,
      tag_9_20,tag_9_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c9.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_9_8,stay_9_9,stay_9_10,stay_9_11,stay_9_12,stay_9_13,
      stay_9_14,stay_9_15,stay_9_16,stay_9_17,stay_9_18,stay_9_19,
      stay_9_20,stay_9_21,by simp⟩

theorem certified10 : Certified c10 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p10.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_10_0,off_10_1,off_10_2,off_10_3,off_10_4,off_10_5,
      off_10_6,off_10_7,off_10_8,off_10_9,off_10_10,off_10_11,
      off_10_12,off_10_13,off_10_14,off_10_15,off_10_16,off_10_17,
      off_10_18,off_10_19,off_10_20,off_10_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p10.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_10_8,del_10_9,del_10_10,del_10_11,del_10_12,del_10_13,
      del_10_14,del_10_15,del_10_16,del_10_17,del_10_18,del_10_19,
      del_10_20,del_10_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c10.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_10_8,tag_10_9,tag_10_10,tag_10_11,tag_10_12,tag_10_13,
      tag_10_14,tag_10_15,tag_10_16,tag_10_17,tag_10_18,tag_10_19,
      tag_10_20,tag_10_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c10.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_10_8,stay_10_9,stay_10_10,stay_10_11,stay_10_12,stay_10_13,
      stay_10_14,stay_10_15,stay_10_16,stay_10_17,stay_10_18,stay_10_19,
      stay_10_20,stay_10_21,by simp⟩

theorem certified11 : Certified c11 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p11.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_11_0,off_11_1,off_11_2,off_11_3,off_11_4,off_11_5,
      off_11_6,off_11_7,off_11_8,off_11_9,off_11_10,off_11_11,
      off_11_12,off_11_13,off_11_14,off_11_15,off_11_16,off_11_17,
      off_11_18,off_11_19,off_11_20,off_11_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p11.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_11_8,del_11_9,del_11_10,del_11_11,del_11_12,del_11_13,
      del_11_14,del_11_15,del_11_16,del_11_17,del_11_18,del_11_19,
      del_11_20,del_11_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c11.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_11_8,tag_11_9,tag_11_10,tag_11_11,tag_11_12,tag_11_13,
      tag_11_14,tag_11_15,tag_11_16,tag_11_17,tag_11_18,tag_11_19,
      tag_11_20,tag_11_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c11.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_11_8,stay_11_9,stay_11_10,stay_11_11,stay_11_12,stay_11_13,
      stay_11_14,stay_11_15,stay_11_16,stay_11_17,stay_11_18,stay_11_19,
      stay_11_20,stay_11_21,by simp⟩

theorem certified12 : Certified c12 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p12.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_12_0,off_12_1,off_12_2,off_12_3,off_12_4,off_12_5,
      off_12_6,off_12_7,off_12_8,off_12_9,off_12_10,off_12_11,
      off_12_12,off_12_13,off_12_14,off_12_15,off_12_16,off_12_17,
      off_12_18,off_12_19,off_12_20,off_12_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p12.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_12_8,del_12_9,del_12_10,del_12_11,del_12_12,del_12_13,
      del_12_14,del_12_15,del_12_16,del_12_17,del_12_18,del_12_19,
      del_12_20,del_12_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c12.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_12_8,tag_12_9,tag_12_10,tag_12_11,tag_12_12,tag_12_13,
      tag_12_14,tag_12_15,tag_12_16,tag_12_17,tag_12_18,tag_12_19,
      tag_12_20,tag_12_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c12.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_12_8,stay_12_9,stay_12_10,stay_12_11,stay_12_12,stay_12_13,
      stay_12_14,stay_12_15,stay_12_16,stay_12_17,stay_12_18,stay_12_19,
      stay_12_20,stay_12_21,by simp⟩

theorem certified13 : Certified c13 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p13.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_13_0,off_13_1,off_13_2,off_13_3,off_13_4,off_13_5,
      off_13_6,off_13_7,off_13_8,off_13_9,off_13_10,off_13_11,
      off_13_12,off_13_13,off_13_14,off_13_15,off_13_16,off_13_17,
      off_13_18,off_13_19,off_13_20,off_13_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p13.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_13_8,del_13_9,del_13_10,del_13_11,del_13_12,del_13_13,
      del_13_14,del_13_15,del_13_16,del_13_17,del_13_18,del_13_19,
      del_13_20,del_13_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c13.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_13_8,tag_13_9,tag_13_10,tag_13_11,tag_13_12,tag_13_13,
      tag_13_14,tag_13_15,tag_13_16,tag_13_17,tag_13_18,tag_13_19,
      tag_13_20,tag_13_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c13.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_13_8,stay_13_9,stay_13_10,stay_13_11,stay_13_12,stay_13_13,
      stay_13_14,stay_13_15,stay_13_16,stay_13_17,stay_13_18,stay_13_19,
      stay_13_20,stay_13_21,by simp⟩

theorem certified14 : Certified c14 := by
  refine ⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2,?_,?_,?_,?_⟩
  · change ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p14.offTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨off_14_0,off_14_1,off_14_2,off_14_3,off_14_4,off_14_5,
      off_14_6,off_14_7,off_14_8,off_14_9,off_14_10,off_14_11,
      off_14_12,off_14_13,off_14_14,off_14_15,off_14_16,off_14_17,
      off_14_18,off_14_19,off_14_20,off_14_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], p14.delTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨del_14_8,del_14_9,del_14_10,del_14_11,del_14_12,del_14_13,
      del_14_14,del_14_15,del_14_16,del_14_17,del_14_18,del_14_19,
      del_14_20,del_14_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c14.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_14_8,tag_14_9,tag_14_10,tag_14_11,tag_14_12,tag_14_13,
      tag_14_14,tag_14_15,tag_14_16,tag_14_17,tag_14_18,tag_14_19,
      tag_14_20,tag_14_21,by simp⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c14.stayTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_14_8,stay_14_9,stay_14_10,stay_14_11,stay_14_12,stay_14_13,
      stay_14_14,stay_14_15,stay_14_16,stay_14_17,stay_14_18,stay_14_19,
      stay_14_20,stay_14_21,by simp⟩


theorem forcedZero {b : Layers.Branch} {f : Fork.Support} {h a X : ℕ}
    {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}
    (test : Erdos151.Cap21.Paired.dryOnly f b)
    (profile : jointBare b f h a X 177 D L U sharp) : X = 0 := by
  simp only [Erdos151.Cap21.Paired.dryOnly,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at test
  rcases test with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩
  · exact diagonal certified0 certified1 certified2 certified3 certified4 profile
  · exact narrow certified5 certified6 certified7 certified8 certified9 certified10 profile
  · exact wide certified11 certified12 certified13 certified14 profile

#print axioms forcedZero
end Erdos151.Cap21.Limit.PositiveScreen
