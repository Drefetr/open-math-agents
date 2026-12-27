import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle5 : plan5.idleLine := by decide +kernel
theorem lines5 : caps5.side := by decide +kernel
theorem vectors5 : plan5.vectors := by decide +kernel
theorem table5 : fast5.checked := by decide +kernel

theorem tag_5_8 : caps5.tagTest 8 := by decide +kernel
theorem tag_5_9 : caps5.tagTest 9 := by decide +kernel
theorem tag_5_10 : caps5.tagTest 10 := by decide +kernel
theorem tag_5_11 : caps5.tagTest 11 := by decide +kernel
theorem tag_5_12 : caps5.tagTest 12 := by decide +kernel
theorem tag_5_13 : caps5.tagTest 13 := by decide +kernel
theorem tag_5_14 : caps5.tagTest 14 := by decide +kernel
theorem tag_5_15 : caps5.tagTest 15 := by decide +kernel
theorem tag_5_16 : caps5.tagTest 16 := by decide +kernel
theorem tag_5_17 : caps5.tagTest 17 := by decide +kernel
theorem tag_5_18 : caps5.tagTest 18 := by decide +kernel
theorem tag_5_19 : caps5.tagTest 19 := by decide +kernel
theorem tag_5_20 : caps5.tagTest 20 := by decide +kernel
theorem tag_5_21 : caps5.tagTest 21 := by decide +kernel
theorem stay_5_8 : fast5.test 8 := by decide +kernel
theorem stay_5_9 : fast5.test 9 := by decide +kernel
theorem stay_5_10 : fast5.test 10 := by decide +kernel
theorem stay_5_11 : fast5.test 11 := by decide +kernel
theorem stay_5_12 : fast5.test 12 := by decide +kernel
theorem stay_5_13 : fast5.test 13 := by decide +kernel
theorem stay_5_14 : fast5.test 14 := by decide +kernel
theorem stay_5_15 : fast5.test 15 := by decide +kernel
theorem stay_5_16 : fast5.test 16 := by decide +kernel
theorem stay_5_17 : fast5.test 17 := by decide +kernel
theorem stay_5_18 : fast5.test 18 := by decide +kernel
theorem stay_5_19 : fast5.test 19 := by decide +kernel
theorem stay_5_20 : fast5.test 20 := by decide +kernel
theorem stay_5_21 : fast5.test 21 := by decide +kernel

theorem checked5 : Certified caps5 := by
  refine ⟨lines5,idle5,vectors5,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps5.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_5_8,tag_5_9,tag_5_10,tag_5_11,tag_5_12,tag_5_13,tag_5_14,
      tag_5_15,tag_5_16,tag_5_17,tag_5_18,tag_5_19,tag_5_20,tag_5_21,by simp⟩
  · apply checkStay table5
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast5.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_5_8,stay_5_9,stay_5_10,stay_5_11,stay_5_12,stay_5_13,stay_5_14,
      stay_5_15,stay_5_16,stay_5_17,stay_5_18,stay_5_19,stay_5_20,stay_5_21,by simp⟩

#print axioms checked5
end Erdos151.Cap21.Limit.StepThree
