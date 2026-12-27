import EightScreen
import EightOff0_0
import EightOff1_0
import EightOff2_0
import EightOff3_0
import EightDel0_0
import EightDel0_1
import EightDel0_2
import EightDel1_0
import EightDel1_1
import EightDel1_2
import EightDel2_0
import EightDel2_1
import EightDel2_2
import EightDel3_0
import EightDel3_1
import EightDel3_2
import EightTag0_0
import EightTag1_0
import EightTag2_0
import EightTag3_0
import EightStay0_0
import EightStay1_0
import EightStay2_0
import EightStay3_0

/-! Assemble the four finite plans. Each component theorem checks
    its own slice of the row domain by kernel reduction. -/
namespace Erdos151.Cap21.Limit.EightScreen
open Erdos151.PriceCheck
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
  refine ⟨linesOK.2.2.2,idleLines.2.2.2,?_,?_,?_,?_⟩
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

/-- Even before imposing the two integer counts, every possible first
    host has score 13 and the combined count lies in (457/12, 116/3). -/
theorem forcedBand177 {sharp D L U z}
    (profile : jointFirst branch flags 177 D L U sharp) (unit : firstUnit D L z) :
    Erdos151.Adaptive.Trial.initial z - 26 = 13 ∧
      457*D < 12*combined L U ∧ 3*combined L U < 116*D :=
  interval_bound certified0 certified1 certified2 certified3 profile unit

theorem noJoint177 (sharp : Bool) (h t : ℕ) (D : ℤ) (L : Profile) (U : Entries) :
    ¬ jointEight branch flags h t 177 D L U sharp :=
  exclusion certified0 certified1 certified2 certified3 sharp h t D L U

#print axioms certified0
#print axioms certified1
#print axioms certified2
#print axioms certified3
#print axioms forcedBand177
#print axioms noJoint177
end Erdos151.Cap21.Limit.EightScreen
