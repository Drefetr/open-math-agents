import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle45 : plan45.idleLine := by decide +kernel
theorem lines45 : caps45.side := by decide +kernel
theorem vectors45 : plan45.vectors := by decide +kernel
theorem table45 : fast45.checked := by decide +kernel

theorem tag_45_8 : caps45.tagTest 8 := by decide +kernel
theorem tag_45_9 : caps45.tagTest 9 := by decide +kernel
theorem tag_45_10 : caps45.tagTest 10 := by decide +kernel
theorem tag_45_11 : caps45.tagTest 11 := by decide +kernel
theorem tag_45_12 : caps45.tagTest 12 := by decide +kernel
theorem tag_45_13 : caps45.tagTest 13 := by decide +kernel
theorem tag_45_14 : caps45.tagTest 14 := by decide +kernel
theorem tag_45_15 : caps45.tagTest 15 := by decide +kernel
theorem tag_45_16 : caps45.tagTest 16 := by decide +kernel
theorem tag_45_17 : caps45.tagTest 17 := by decide +kernel
theorem tag_45_18 : caps45.tagTest 18 := by decide +kernel
theorem tag_45_19 : caps45.tagTest 19 := by decide +kernel
theorem tag_45_20 : caps45.tagTest 20 := by decide +kernel
theorem tag_45_21 : caps45.tagTest 21 := by decide +kernel
theorem stay_45_8 : fast45.test 8 := by decide +kernel
theorem stay_45_9 : fast45.test 9 := by decide +kernel
theorem stay_45_10 : fast45.test 10 := by decide +kernel
theorem stay_45_11 : fast45.test 11 := by decide +kernel
theorem stay_45_12 : fast45.test 12 := by decide +kernel
theorem stay_45_13 : fast45.test 13 := by decide +kernel
theorem stay_45_14 : fast45.test 14 := by decide +kernel
theorem stay_45_15 : fast45.test 15 := by decide +kernel
theorem stay_45_16 : fast45.test 16 := by decide +kernel
theorem stay_45_17 : fast45.test 17 := by decide +kernel
theorem stay_45_18 : fast45.test 18 := by decide +kernel
theorem stay_45_19 : fast45.test 19 := by decide +kernel
theorem stay_45_20 : fast45.test 20 := by decide +kernel
theorem stay_45_21 : fast45.test 21 := by decide +kernel

theorem checked45 : Certified caps45 := by
  refine ⟨lines45,idle45,vectors45,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps45.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_45_8,tag_45_9,tag_45_10,tag_45_11,tag_45_12,tag_45_13,tag_45_14,
      tag_45_15,tag_45_16,tag_45_17,tag_45_18,tag_45_19,tag_45_20,tag_45_21,by simp⟩
  · apply checkStay table45
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast45.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_45_8,stay_45_9,stay_45_10,stay_45_11,stay_45_12,stay_45_13,stay_45_14,
      stay_45_15,stay_45_16,stay_45_17,stay_45_18,stay_45_19,stay_45_20,stay_45_21,by simp⟩

#print axioms checked45
end Erdos151.Cap21.Limit.StepThree
