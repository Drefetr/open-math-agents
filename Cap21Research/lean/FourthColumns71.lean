import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle71 : plan71.idleLine := by decide +kernel
theorem lines71 : caps71.side := by decide +kernel
theorem vectors71 : plan71.vectors := by decide +kernel
theorem table71 : fast71.checked := by decide +kernel

theorem tag_71_8 : caps71.tagTest 8 := by decide +kernel
theorem tag_71_9 : caps71.tagTest 9 := by decide +kernel
theorem tag_71_10 : caps71.tagTest 10 := by decide +kernel
theorem tag_71_11 : caps71.tagTest 11 := by decide +kernel
theorem tag_71_12 : caps71.tagTest 12 := by decide +kernel
theorem tag_71_13 : caps71.tagTest 13 := by decide +kernel
theorem tag_71_14 : caps71.tagTest 14 := by decide +kernel
theorem tag_71_15 : caps71.tagTest 15 := by decide +kernel
theorem tag_71_16 : caps71.tagTest 16 := by decide +kernel
theorem tag_71_17 : caps71.tagTest 17 := by decide +kernel
theorem tag_71_18 : caps71.tagTest 18 := by decide +kernel
theorem tag_71_19 : caps71.tagTest 19 := by decide +kernel
theorem tag_71_20 : caps71.tagTest 20 := by decide +kernel
theorem tag_71_21 : caps71.tagTest 21 := by decide +kernel
theorem stay_71_8 : fast71.test 8 := by decide +kernel
theorem stay_71_9 : fast71.test 9 := by decide +kernel
theorem stay_71_10 : fast71.test 10 := by decide +kernel
theorem stay_71_11 : fast71.test 11 := by decide +kernel
theorem stay_71_12 : fast71.test 12 := by decide +kernel
theorem stay_71_13 : fast71.test 13 := by decide +kernel
theorem stay_71_14 : fast71.test 14 := by decide +kernel
theorem stay_71_15 : fast71.test 15 := by decide +kernel
theorem stay_71_16 : fast71.test 16 := by decide +kernel
theorem stay_71_17 : fast71.test 17 := by decide +kernel
theorem stay_71_18 : fast71.test 18 := by decide +kernel
theorem stay_71_19 : fast71.test 19 := by decide +kernel
theorem stay_71_20 : fast71.test 20 := by decide +kernel
theorem stay_71_21 : fast71.test 21 := by decide +kernel

theorem checked71 : Certified caps71 := by
  refine ⟨lines71,idle71,vectors71,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps71.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_71_8,tag_71_9,tag_71_10,tag_71_11,tag_71_12,tag_71_13,tag_71_14,
      tag_71_15,tag_71_16,tag_71_17,tag_71_18,tag_71_19,tag_71_20,tag_71_21,by simp⟩
  · apply checkStay table71
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast71.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_71_8,stay_71_9,stay_71_10,stay_71_11,stay_71_12,stay_71_13,stay_71_14,
      stay_71_15,stay_71_16,stay_71_17,stay_71_18,stay_71_19,stay_71_20,stay_71_21,by simp⟩

#print axioms checked71
end Erdos151.Cap21.Limit.StepFour
