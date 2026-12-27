import MaxRates
import MaxVec00
import MaxVec01
import MaxVec02
import MaxVec03
import MaxVec04
import MaxVec05
import MaxVec06
import MaxVec07
import MaxVec08
import MaxVec09
import MaxVec10
import MaxVec11
import MaxVec12
import MaxVec13
import MaxTag0_0
import MaxStay0_0
import MaxTag1_0
import MaxStay1_0
import MaxTag2_0
import MaxStay2_0
import MaxTag3_0
import MaxStay3_0
import MaxTag4_0
import MaxStay4_0
import MaxTag5_0
import MaxStay5_0
import MaxTag6_0
import MaxStay6_0
import MaxTag7_0
import MaxStay7_0
import MaxTag8_0
import MaxStay8_0
import MaxTag9_0
import MaxStay9_0
import MaxTag10_0
import MaxStay10_0
import MaxTag11_0
import MaxStay11_0
import MaxTag12_0
import MaxStay12_0
import MaxTag13_0
import MaxStay13_0
import MaxTag14_0
import MaxStay14_0
import MaxTag15_0
import MaxStay15_0
import MaxTag16_0
import MaxStay16_0
import MaxTag17_0
import MaxStay17_0
import MaxTag18_0
import MaxStay18_0
import MaxTag19_0
import MaxStay19_0
import MaxTag20_0
import MaxStay20_0
import MaxTag21_0
import MaxStay21_0
import MaxTag22_0
import MaxStay22_0
import MaxTag23_0
import MaxStay23_0
import MaxTag24_0
import MaxStay24_0
import MaxTag25_0
import MaxStay25_0
import MaxTag26_0
import MaxStay26_0
import MaxTag27_0
import MaxStay27_0
import MaxTag28_0
import MaxStay28_0
import MaxTag29_0
import MaxStay29_0
import MaxTag30_0
import MaxStay30_0
import MaxTag31_0
import MaxStay31_0
import MaxTag32_0
import MaxStay32_0
import MaxTag33_0
import MaxStay33_0
import MaxTag34_0
import MaxStay34_0
import MaxTag35_0
import MaxStay35_0
import MaxTag36_0
import MaxStay36_0
import MaxTag37_0
import MaxStay37_0
import MaxTag38_0
import MaxStay38_0
import MaxTag39_0
import MaxStay39_0
import MaxTag40_0
import MaxStay40_0
import MaxTag41_0
import MaxStay41_0
import MaxTag42_0
import MaxStay42_0
import MaxTag43_0
import MaxStay43_0
import MaxTag44_0
import MaxStay44_0
import MaxTag45_0
import MaxStay45_0
import MaxTag46_0
import MaxStay46_0
import MaxTag47_0
import MaxStay47_0
import MaxTag48_0
import MaxStay48_0
import MaxTag49_0
import MaxStay49_0
import MaxTag50_0
import MaxStay50_0
import MaxTag51_0
import MaxStay51_0
import MaxTag52_0
import MaxStay52_0

namespace Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck MaxScreen
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem stay_all {t : Fast} (checked : t.checked)
    (all : ∀ m ∈ interval 8 21, t.test m) : ∀ m ∈ interval 8 21, t.c.stayTest m := by
  intro m hm
  apply Fast.sound _ checked (all m hm)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
  have := List.mem_range.mp hn
  omega

theorem proved0 : r0.proved := by
  refine ⟨c0,⟨linesOK.1,idleLines.1,vectors0,?_,?_⟩,reduction0⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c0.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_0_8,tag_0_9,tag_0_10,tag_0_11,tag_0_12,tag_0_13,tag_0_14,
      tag_0_15,tag_0_16,tag_0_17,tag_0_18,tag_0_19,tag_0_20,tag_0_21,by simp⟩
  · apply stay_all table0
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t0.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_0_8,stay_0_9,stay_0_10,stay_0_11,stay_0_12,stay_0_13,stay_0_14,
      stay_0_15,stay_0_16,stay_0_17,stay_0_18,stay_0_19,stay_0_20,stay_0_21,by simp⟩

theorem proved1 : r1.proved := by
  refine ⟨c1,⟨linesOK.2.1,idleLines.2.1,vectors1,?_,?_⟩,reduction1⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c1.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_1_8,tag_1_9,tag_1_10,tag_1_11,tag_1_12,tag_1_13,tag_1_14,
      tag_1_15,tag_1_16,tag_1_17,tag_1_18,tag_1_19,tag_1_20,tag_1_21,by simp⟩
  · apply stay_all table1
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t1.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_1_8,stay_1_9,stay_1_10,stay_1_11,stay_1_12,stay_1_13,stay_1_14,
      stay_1_15,stay_1_16,stay_1_17,stay_1_18,stay_1_19,stay_1_20,stay_1_21,by simp⟩

theorem proved2 : r2.proved := by
  refine ⟨c2,⟨linesOK.2.2.1,idleLines.2.2.1,vectors2,?_,?_⟩,reduction2⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c2.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_2_8,tag_2_9,tag_2_10,tag_2_11,tag_2_12,tag_2_13,tag_2_14,
      tag_2_15,tag_2_16,tag_2_17,tag_2_18,tag_2_19,tag_2_20,tag_2_21,by simp⟩
  · apply stay_all table2
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t2.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_2_8,stay_2_9,stay_2_10,stay_2_11,stay_2_12,stay_2_13,stay_2_14,
      stay_2_15,stay_2_16,stay_2_17,stay_2_18,stay_2_19,stay_2_20,stay_2_21,by simp⟩

theorem proved3 : r3.proved := by
  refine ⟨c3,⟨linesOK.2.2.2.1,idleLines.2.2.2.1,vectors3,?_,?_⟩,reduction3⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c3.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_3_8,tag_3_9,tag_3_10,tag_3_11,tag_3_12,tag_3_13,tag_3_14,
      tag_3_15,tag_3_16,tag_3_17,tag_3_18,tag_3_19,tag_3_20,tag_3_21,by simp⟩
  · apply stay_all table3
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t3.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_3_8,stay_3_9,stay_3_10,stay_3_11,stay_3_12,stay_3_13,stay_3_14,
      stay_3_15,stay_3_16,stay_3_17,stay_3_18,stay_3_19,stay_3_20,stay_3_21,by simp⟩

theorem proved4 : r4.proved := by
  refine ⟨c4,⟨linesOK.2.2.2.2.1,idleLines.2.2.2.2.1,vectors4,?_,?_⟩,reduction4⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c4.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_4_8,tag_4_9,tag_4_10,tag_4_11,tag_4_12,tag_4_13,tag_4_14,
      tag_4_15,tag_4_16,tag_4_17,tag_4_18,tag_4_19,tag_4_20,tag_4_21,by simp⟩
  · apply stay_all table4
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t4.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_4_8,stay_4_9,stay_4_10,stay_4_11,stay_4_12,stay_4_13,stay_4_14,
      stay_4_15,stay_4_16,stay_4_17,stay_4_18,stay_4_19,stay_4_20,stay_4_21,by simp⟩

theorem proved5 : r5.proved := by
  refine ⟨c5,⟨linesOK.2.2.2.2.2.1,idleLines.2.2.2.2.2.1,vectors5,?_,?_⟩,reduction5⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c5.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_5_8,tag_5_9,tag_5_10,tag_5_11,tag_5_12,tag_5_13,tag_5_14,
      tag_5_15,tag_5_16,tag_5_17,tag_5_18,tag_5_19,tag_5_20,tag_5_21,by simp⟩
  · apply stay_all table5
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t5.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_5_8,stay_5_9,stay_5_10,stay_5_11,stay_5_12,stay_5_13,stay_5_14,
      stay_5_15,stay_5_16,stay_5_17,stay_5_18,stay_5_19,stay_5_20,stay_5_21,by simp⟩

theorem proved6 : r6.proved := by
  refine ⟨c6,⟨linesOK.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.1,vectors6,?_,?_⟩,reduction6⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c6.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_6_8,tag_6_9,tag_6_10,tag_6_11,tag_6_12,tag_6_13,tag_6_14,
      tag_6_15,tag_6_16,tag_6_17,tag_6_18,tag_6_19,tag_6_20,tag_6_21,by simp⟩
  · apply stay_all table6
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t6.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_6_8,stay_6_9,stay_6_10,stay_6_11,stay_6_12,stay_6_13,stay_6_14,
      stay_6_15,stay_6_16,stay_6_17,stay_6_18,stay_6_19,stay_6_20,stay_6_21,by simp⟩

theorem proved7 : r7.proved := by
  refine ⟨c7,⟨linesOK.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.1,vectors7,?_,?_⟩,reduction7⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c7.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_7_8,tag_7_9,tag_7_10,tag_7_11,tag_7_12,tag_7_13,tag_7_14,
      tag_7_15,tag_7_16,tag_7_17,tag_7_18,tag_7_19,tag_7_20,tag_7_21,by simp⟩
  · apply stay_all table7
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t7.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_7_8,stay_7_9,stay_7_10,stay_7_11,stay_7_12,stay_7_13,stay_7_14,
      stay_7_15,stay_7_16,stay_7_17,stay_7_18,stay_7_19,stay_7_20,stay_7_21,by simp⟩

theorem proved8 : r8.proved := by
  refine ⟨c8,⟨linesOK.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.1,vectors8,?_,?_⟩,reduction8⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c8.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_8_8,tag_8_9,tag_8_10,tag_8_11,tag_8_12,tag_8_13,tag_8_14,
      tag_8_15,tag_8_16,tag_8_17,tag_8_18,tag_8_19,tag_8_20,tag_8_21,by simp⟩
  · apply stay_all table8
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t8.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_8_8,stay_8_9,stay_8_10,stay_8_11,stay_8_12,stay_8_13,stay_8_14,
      stay_8_15,stay_8_16,stay_8_17,stay_8_18,stay_8_19,stay_8_20,stay_8_21,by simp⟩

theorem proved9 : r9.proved := by
  refine ⟨c9,⟨linesOK.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.1,vectors9,?_,?_⟩,reduction9⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c9.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_9_8,tag_9_9,tag_9_10,tag_9_11,tag_9_12,tag_9_13,tag_9_14,
      tag_9_15,tag_9_16,tag_9_17,tag_9_18,tag_9_19,tag_9_20,tag_9_21,by simp⟩
  · apply stay_all table9
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t9.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_9_8,stay_9_9,stay_9_10,stay_9_11,stay_9_12,stay_9_13,stay_9_14,
      stay_9_15,stay_9_16,stay_9_17,stay_9_18,stay_9_19,stay_9_20,stay_9_21,by simp⟩

theorem proved10 : r10.proved := by
  refine ⟨c10,⟨linesOK.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.1,vectors10,?_,?_⟩,reduction10⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c10.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_10_8,tag_10_9,tag_10_10,tag_10_11,tag_10_12,tag_10_13,tag_10_14,
      tag_10_15,tag_10_16,tag_10_17,tag_10_18,tag_10_19,tag_10_20,tag_10_21,by simp⟩
  · apply stay_all table10
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t10.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_10_8,stay_10_9,stay_10_10,stay_10_11,stay_10_12,stay_10_13,stay_10_14,
      stay_10_15,stay_10_16,stay_10_17,stay_10_18,stay_10_19,stay_10_20,stay_10_21,by simp⟩

theorem proved11 : r11.proved := by
  refine ⟨c11,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.1,vectors11,?_,?_⟩,reduction11⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c11.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_11_8,tag_11_9,tag_11_10,tag_11_11,tag_11_12,tag_11_13,tag_11_14,
      tag_11_15,tag_11_16,tag_11_17,tag_11_18,tag_11_19,tag_11_20,tag_11_21,by simp⟩
  · apply stay_all table11
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t11.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_11_8,stay_11_9,stay_11_10,stay_11_11,stay_11_12,stay_11_13,stay_11_14,
      stay_11_15,stay_11_16,stay_11_17,stay_11_18,stay_11_19,stay_11_20,stay_11_21,by simp⟩

theorem proved12 : r12.proved := by
  refine ⟨c12,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors12,?_,?_⟩,reduction12⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c12.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_12_8,tag_12_9,tag_12_10,tag_12_11,tag_12_12,tag_12_13,tag_12_14,
      tag_12_15,tag_12_16,tag_12_17,tag_12_18,tag_12_19,tag_12_20,tag_12_21,by simp⟩
  · apply stay_all table12
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t12.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_12_8,stay_12_9,stay_12_10,stay_12_11,stay_12_12,stay_12_13,stay_12_14,
      stay_12_15,stay_12_16,stay_12_17,stay_12_18,stay_12_19,stay_12_20,stay_12_21,by simp⟩

theorem proved13 : r13.proved := by
  refine ⟨c13,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors13,?_,?_⟩,reduction13⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c13.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_13_8,tag_13_9,tag_13_10,tag_13_11,tag_13_12,tag_13_13,tag_13_14,
      tag_13_15,tag_13_16,tag_13_17,tag_13_18,tag_13_19,tag_13_20,tag_13_21,by simp⟩
  · apply stay_all table13
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t13.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_13_8,stay_13_9,stay_13_10,stay_13_11,stay_13_12,stay_13_13,stay_13_14,
      stay_13_15,stay_13_16,stay_13_17,stay_13_18,stay_13_19,stay_13_20,stay_13_21,by simp⟩

theorem proved14 : r14.proved := by
  refine ⟨c14,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors14,?_,?_⟩,reduction14⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c14.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_14_8,tag_14_9,tag_14_10,tag_14_11,tag_14_12,tag_14_13,tag_14_14,
      tag_14_15,tag_14_16,tag_14_17,tag_14_18,tag_14_19,tag_14_20,tag_14_21,by simp⟩
  · apply stay_all table14
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t14.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_14_8,stay_14_9,stay_14_10,stay_14_11,stay_14_12,stay_14_13,stay_14_14,
      stay_14_15,stay_14_16,stay_14_17,stay_14_18,stay_14_19,stay_14_20,stay_14_21,by simp⟩

theorem proved15 : r15.proved := by
  refine ⟨c15,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors15,?_,?_⟩,reduction15⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c15.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_15_8,tag_15_9,tag_15_10,tag_15_11,tag_15_12,tag_15_13,tag_15_14,
      tag_15_15,tag_15_16,tag_15_17,tag_15_18,tag_15_19,tag_15_20,tag_15_21,by simp⟩
  · apply stay_all table15
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t15.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_15_8,stay_15_9,stay_15_10,stay_15_11,stay_15_12,stay_15_13,stay_15_14,
      stay_15_15,stay_15_16,stay_15_17,stay_15_18,stay_15_19,stay_15_20,stay_15_21,by simp⟩

theorem proved16 : r16.proved := by
  refine ⟨c16,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors16,?_,?_⟩,reduction16⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c16.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_16_8,tag_16_9,tag_16_10,tag_16_11,tag_16_12,tag_16_13,tag_16_14,
      tag_16_15,tag_16_16,tag_16_17,tag_16_18,tag_16_19,tag_16_20,tag_16_21,by simp⟩
  · apply stay_all table16
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t16.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_16_8,stay_16_9,stay_16_10,stay_16_11,stay_16_12,stay_16_13,stay_16_14,
      stay_16_15,stay_16_16,stay_16_17,stay_16_18,stay_16_19,stay_16_20,stay_16_21,by simp⟩

theorem proved17 : r17.proved := by
  refine ⟨c17,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors17,?_,?_⟩,reduction17⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c17.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_17_8,tag_17_9,tag_17_10,tag_17_11,tag_17_12,tag_17_13,tag_17_14,
      tag_17_15,tag_17_16,tag_17_17,tag_17_18,tag_17_19,tag_17_20,tag_17_21,by simp⟩
  · apply stay_all table17
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t17.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_17_8,stay_17_9,stay_17_10,stay_17_11,stay_17_12,stay_17_13,stay_17_14,
      stay_17_15,stay_17_16,stay_17_17,stay_17_18,stay_17_19,stay_17_20,stay_17_21,by simp⟩

theorem proved18 : r18.proved := by
  refine ⟨c18,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors18,?_,?_⟩,reduction18⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c18.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_18_8,tag_18_9,tag_18_10,tag_18_11,tag_18_12,tag_18_13,tag_18_14,
      tag_18_15,tag_18_16,tag_18_17,tag_18_18,tag_18_19,tag_18_20,tag_18_21,by simp⟩
  · apply stay_all table18
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t18.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_18_8,stay_18_9,stay_18_10,stay_18_11,stay_18_12,stay_18_13,stay_18_14,
      stay_18_15,stay_18_16,stay_18_17,stay_18_18,stay_18_19,stay_18_20,stay_18_21,by simp⟩

theorem proved19 : r19.proved := by
  refine ⟨c19,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors19,?_,?_⟩,reduction19⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c19.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_19_8,tag_19_9,tag_19_10,tag_19_11,tag_19_12,tag_19_13,tag_19_14,
      tag_19_15,tag_19_16,tag_19_17,tag_19_18,tag_19_19,tag_19_20,tag_19_21,by simp⟩
  · apply stay_all table19
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t19.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_19_8,stay_19_9,stay_19_10,stay_19_11,stay_19_12,stay_19_13,stay_19_14,
      stay_19_15,stay_19_16,stay_19_17,stay_19_18,stay_19_19,stay_19_20,stay_19_21,by simp⟩

theorem proved20 : r20.proved := by
  refine ⟨c20,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors20,?_,?_⟩,reduction20⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c20.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_20_8,tag_20_9,tag_20_10,tag_20_11,tag_20_12,tag_20_13,tag_20_14,
      tag_20_15,tag_20_16,tag_20_17,tag_20_18,tag_20_19,tag_20_20,tag_20_21,by simp⟩
  · apply stay_all table20
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t20.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_20_8,stay_20_9,stay_20_10,stay_20_11,stay_20_12,stay_20_13,stay_20_14,
      stay_20_15,stay_20_16,stay_20_17,stay_20_18,stay_20_19,stay_20_20,stay_20_21,by simp⟩

theorem proved21 : r21.proved := by
  refine ⟨c21,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors21,?_,?_⟩,reduction21⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c21.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_21_8,tag_21_9,tag_21_10,tag_21_11,tag_21_12,tag_21_13,tag_21_14,
      tag_21_15,tag_21_16,tag_21_17,tag_21_18,tag_21_19,tag_21_20,tag_21_21,by simp⟩
  · apply stay_all table21
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t21.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_21_8,stay_21_9,stay_21_10,stay_21_11,stay_21_12,stay_21_13,stay_21_14,
      stay_21_15,stay_21_16,stay_21_17,stay_21_18,stay_21_19,stay_21_20,stay_21_21,by simp⟩

theorem proved22 : r22.proved := by
  refine ⟨c22,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors22,?_,?_⟩,reduction22⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c22.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_22_8,tag_22_9,tag_22_10,tag_22_11,tag_22_12,tag_22_13,tag_22_14,
      tag_22_15,tag_22_16,tag_22_17,tag_22_18,tag_22_19,tag_22_20,tag_22_21,by simp⟩
  · apply stay_all table22
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t22.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_22_8,stay_22_9,stay_22_10,stay_22_11,stay_22_12,stay_22_13,stay_22_14,
      stay_22_15,stay_22_16,stay_22_17,stay_22_18,stay_22_19,stay_22_20,stay_22_21,by simp⟩

theorem proved23 : r23.proved := by
  refine ⟨c23,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors23,?_,?_⟩,reduction23⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c23.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_23_8,tag_23_9,tag_23_10,tag_23_11,tag_23_12,tag_23_13,tag_23_14,
      tag_23_15,tag_23_16,tag_23_17,tag_23_18,tag_23_19,tag_23_20,tag_23_21,by simp⟩
  · apply stay_all table23
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t23.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_23_8,stay_23_9,stay_23_10,stay_23_11,stay_23_12,stay_23_13,stay_23_14,
      stay_23_15,stay_23_16,stay_23_17,stay_23_18,stay_23_19,stay_23_20,stay_23_21,by simp⟩

theorem proved24 : r24.proved := by
  refine ⟨c24,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors24,?_,?_⟩,reduction24⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c24.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_24_8,tag_24_9,tag_24_10,tag_24_11,tag_24_12,tag_24_13,tag_24_14,
      tag_24_15,tag_24_16,tag_24_17,tag_24_18,tag_24_19,tag_24_20,tag_24_21,by simp⟩
  · apply stay_all table24
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t24.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_24_8,stay_24_9,stay_24_10,stay_24_11,stay_24_12,stay_24_13,stay_24_14,
      stay_24_15,stay_24_16,stay_24_17,stay_24_18,stay_24_19,stay_24_20,stay_24_21,by simp⟩

theorem proved25 : r25.proved := by
  refine ⟨c25,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors25,?_,?_⟩,reduction25⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c25.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_25_8,tag_25_9,tag_25_10,tag_25_11,tag_25_12,tag_25_13,tag_25_14,
      tag_25_15,tag_25_16,tag_25_17,tag_25_18,tag_25_19,tag_25_20,tag_25_21,by simp⟩
  · apply stay_all table25
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t25.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_25_8,stay_25_9,stay_25_10,stay_25_11,stay_25_12,stay_25_13,stay_25_14,
      stay_25_15,stay_25_16,stay_25_17,stay_25_18,stay_25_19,stay_25_20,stay_25_21,by simp⟩

theorem proved26 : r26.proved := by
  refine ⟨c26,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors26,?_,?_⟩,reduction26⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c26.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_26_8,tag_26_9,tag_26_10,tag_26_11,tag_26_12,tag_26_13,tag_26_14,
      tag_26_15,tag_26_16,tag_26_17,tag_26_18,tag_26_19,tag_26_20,tag_26_21,by simp⟩
  · apply stay_all table26
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t26.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_26_8,stay_26_9,stay_26_10,stay_26_11,stay_26_12,stay_26_13,stay_26_14,
      stay_26_15,stay_26_16,stay_26_17,stay_26_18,stay_26_19,stay_26_20,stay_26_21,by simp⟩

theorem proved27 : r27.proved := by
  refine ⟨c27,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors27,?_,?_⟩,reduction27⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c27.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_27_8,tag_27_9,tag_27_10,tag_27_11,tag_27_12,tag_27_13,tag_27_14,
      tag_27_15,tag_27_16,tag_27_17,tag_27_18,tag_27_19,tag_27_20,tag_27_21,by simp⟩
  · apply stay_all table27
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t27.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_27_8,stay_27_9,stay_27_10,stay_27_11,stay_27_12,stay_27_13,stay_27_14,
      stay_27_15,stay_27_16,stay_27_17,stay_27_18,stay_27_19,stay_27_20,stay_27_21,by simp⟩

theorem proved28 : r28.proved := by
  refine ⟨c28,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors28,?_,?_⟩,reduction28⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c28.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_28_8,tag_28_9,tag_28_10,tag_28_11,tag_28_12,tag_28_13,tag_28_14,
      tag_28_15,tag_28_16,tag_28_17,tag_28_18,tag_28_19,tag_28_20,tag_28_21,by simp⟩
  · apply stay_all table28
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t28.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_28_8,stay_28_9,stay_28_10,stay_28_11,stay_28_12,stay_28_13,stay_28_14,
      stay_28_15,stay_28_16,stay_28_17,stay_28_18,stay_28_19,stay_28_20,stay_28_21,by simp⟩

theorem proved29 : r29.proved := by
  refine ⟨c29,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors29,?_,?_⟩,reduction29⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c29.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_29_8,tag_29_9,tag_29_10,tag_29_11,tag_29_12,tag_29_13,tag_29_14,
      tag_29_15,tag_29_16,tag_29_17,tag_29_18,tag_29_19,tag_29_20,tag_29_21,by simp⟩
  · apply stay_all table29
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t29.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_29_8,stay_29_9,stay_29_10,stay_29_11,stay_29_12,stay_29_13,stay_29_14,
      stay_29_15,stay_29_16,stay_29_17,stay_29_18,stay_29_19,stay_29_20,stay_29_21,by simp⟩

theorem proved30 : r30.proved := by
  refine ⟨c30,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors30,?_,?_⟩,reduction30⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c30.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_30_8,tag_30_9,tag_30_10,tag_30_11,tag_30_12,tag_30_13,tag_30_14,
      tag_30_15,tag_30_16,tag_30_17,tag_30_18,tag_30_19,tag_30_20,tag_30_21,by simp⟩
  · apply stay_all table30
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t30.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_30_8,stay_30_9,stay_30_10,stay_30_11,stay_30_12,stay_30_13,stay_30_14,
      stay_30_15,stay_30_16,stay_30_17,stay_30_18,stay_30_19,stay_30_20,stay_30_21,by simp⟩

theorem proved31 : r31.proved := by
  refine ⟨c31,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors31,?_,?_⟩,reduction31⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c31.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_31_8,tag_31_9,tag_31_10,tag_31_11,tag_31_12,tag_31_13,tag_31_14,
      tag_31_15,tag_31_16,tag_31_17,tag_31_18,tag_31_19,tag_31_20,tag_31_21,by simp⟩
  · apply stay_all table31
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t31.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_31_8,stay_31_9,stay_31_10,stay_31_11,stay_31_12,stay_31_13,stay_31_14,
      stay_31_15,stay_31_16,stay_31_17,stay_31_18,stay_31_19,stay_31_20,stay_31_21,by simp⟩

theorem proved32 : r32.proved := by
  refine ⟨c32,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors32,?_,?_⟩,reduction32⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c32.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_32_8,tag_32_9,tag_32_10,tag_32_11,tag_32_12,tag_32_13,tag_32_14,
      tag_32_15,tag_32_16,tag_32_17,tag_32_18,tag_32_19,tag_32_20,tag_32_21,by simp⟩
  · apply stay_all table32
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t32.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_32_8,stay_32_9,stay_32_10,stay_32_11,stay_32_12,stay_32_13,stay_32_14,
      stay_32_15,stay_32_16,stay_32_17,stay_32_18,stay_32_19,stay_32_20,stay_32_21,by simp⟩

theorem proved33 : r33.proved := by
  refine ⟨c33,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors33,?_,?_⟩,reduction33⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c33.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_33_8,tag_33_9,tag_33_10,tag_33_11,tag_33_12,tag_33_13,tag_33_14,
      tag_33_15,tag_33_16,tag_33_17,tag_33_18,tag_33_19,tag_33_20,tag_33_21,by simp⟩
  · apply stay_all table33
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t33.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_33_8,stay_33_9,stay_33_10,stay_33_11,stay_33_12,stay_33_13,stay_33_14,
      stay_33_15,stay_33_16,stay_33_17,stay_33_18,stay_33_19,stay_33_20,stay_33_21,by simp⟩

theorem proved34 : r34.proved := by
  refine ⟨c34,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors34,?_,?_⟩,reduction34⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c34.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_34_8,tag_34_9,tag_34_10,tag_34_11,tag_34_12,tag_34_13,tag_34_14,
      tag_34_15,tag_34_16,tag_34_17,tag_34_18,tag_34_19,tag_34_20,tag_34_21,by simp⟩
  · apply stay_all table34
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t34.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_34_8,stay_34_9,stay_34_10,stay_34_11,stay_34_12,stay_34_13,stay_34_14,
      stay_34_15,stay_34_16,stay_34_17,stay_34_18,stay_34_19,stay_34_20,stay_34_21,by simp⟩

theorem proved35 : r35.proved := by
  refine ⟨c35,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors35,?_,?_⟩,reduction35⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c35.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_35_8,tag_35_9,tag_35_10,tag_35_11,tag_35_12,tag_35_13,tag_35_14,
      tag_35_15,tag_35_16,tag_35_17,tag_35_18,tag_35_19,tag_35_20,tag_35_21,by simp⟩
  · apply stay_all table35
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t35.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_35_8,stay_35_9,stay_35_10,stay_35_11,stay_35_12,stay_35_13,stay_35_14,
      stay_35_15,stay_35_16,stay_35_17,stay_35_18,stay_35_19,stay_35_20,stay_35_21,by simp⟩

theorem proved36 : r36.proved := by
  refine ⟨c36,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors36,?_,?_⟩,reduction36⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c36.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_36_8,tag_36_9,tag_36_10,tag_36_11,tag_36_12,tag_36_13,tag_36_14,
      tag_36_15,tag_36_16,tag_36_17,tag_36_18,tag_36_19,tag_36_20,tag_36_21,by simp⟩
  · apply stay_all table36
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t36.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_36_8,stay_36_9,stay_36_10,stay_36_11,stay_36_12,stay_36_13,stay_36_14,
      stay_36_15,stay_36_16,stay_36_17,stay_36_18,stay_36_19,stay_36_20,stay_36_21,by simp⟩

theorem proved37 : r37.proved := by
  refine ⟨c37,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors37,?_,?_⟩,reduction37⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c37.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_37_8,tag_37_9,tag_37_10,tag_37_11,tag_37_12,tag_37_13,tag_37_14,
      tag_37_15,tag_37_16,tag_37_17,tag_37_18,tag_37_19,tag_37_20,tag_37_21,by simp⟩
  · apply stay_all table37
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t37.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_37_8,stay_37_9,stay_37_10,stay_37_11,stay_37_12,stay_37_13,stay_37_14,
      stay_37_15,stay_37_16,stay_37_17,stay_37_18,stay_37_19,stay_37_20,stay_37_21,by simp⟩

theorem proved38 : r38.proved := by
  refine ⟨c38,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors38,?_,?_⟩,reduction38⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c38.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_38_8,tag_38_9,tag_38_10,tag_38_11,tag_38_12,tag_38_13,tag_38_14,
      tag_38_15,tag_38_16,tag_38_17,tag_38_18,tag_38_19,tag_38_20,tag_38_21,by simp⟩
  · apply stay_all table38
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t38.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_38_8,stay_38_9,stay_38_10,stay_38_11,stay_38_12,stay_38_13,stay_38_14,
      stay_38_15,stay_38_16,stay_38_17,stay_38_18,stay_38_19,stay_38_20,stay_38_21,by simp⟩

theorem proved39 : r39.proved := by
  refine ⟨c39,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors39,?_,?_⟩,reduction39⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c39.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_39_8,tag_39_9,tag_39_10,tag_39_11,tag_39_12,tag_39_13,tag_39_14,
      tag_39_15,tag_39_16,tag_39_17,tag_39_18,tag_39_19,tag_39_20,tag_39_21,by simp⟩
  · apply stay_all table39
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t39.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_39_8,stay_39_9,stay_39_10,stay_39_11,stay_39_12,stay_39_13,stay_39_14,
      stay_39_15,stay_39_16,stay_39_17,stay_39_18,stay_39_19,stay_39_20,stay_39_21,by simp⟩

theorem proved40 : r40.proved := by
  refine ⟨c40,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors40,?_,?_⟩,reduction40⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c40.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_40_8,tag_40_9,tag_40_10,tag_40_11,tag_40_12,tag_40_13,tag_40_14,
      tag_40_15,tag_40_16,tag_40_17,tag_40_18,tag_40_19,tag_40_20,tag_40_21,by simp⟩
  · apply stay_all table40
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t40.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_40_8,stay_40_9,stay_40_10,stay_40_11,stay_40_12,stay_40_13,stay_40_14,
      stay_40_15,stay_40_16,stay_40_17,stay_40_18,stay_40_19,stay_40_20,stay_40_21,by simp⟩

theorem proved41 : r41.proved := by
  refine ⟨c41,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors41,?_,?_⟩,reduction41⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c41.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_41_8,tag_41_9,tag_41_10,tag_41_11,tag_41_12,tag_41_13,tag_41_14,
      tag_41_15,tag_41_16,tag_41_17,tag_41_18,tag_41_19,tag_41_20,tag_41_21,by simp⟩
  · apply stay_all table41
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t41.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_41_8,stay_41_9,stay_41_10,stay_41_11,stay_41_12,stay_41_13,stay_41_14,
      stay_41_15,stay_41_16,stay_41_17,stay_41_18,stay_41_19,stay_41_20,stay_41_21,by simp⟩

theorem proved42 : r42.proved := by
  refine ⟨c42,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors42,?_,?_⟩,reduction42⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c42.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_42_8,tag_42_9,tag_42_10,tag_42_11,tag_42_12,tag_42_13,tag_42_14,
      tag_42_15,tag_42_16,tag_42_17,tag_42_18,tag_42_19,tag_42_20,tag_42_21,by simp⟩
  · apply stay_all table42
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t42.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_42_8,stay_42_9,stay_42_10,stay_42_11,stay_42_12,stay_42_13,stay_42_14,
      stay_42_15,stay_42_16,stay_42_17,stay_42_18,stay_42_19,stay_42_20,stay_42_21,by simp⟩

theorem proved43 : r43.proved := by
  refine ⟨c43,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors43,?_,?_⟩,reduction43⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c43.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_43_8,tag_43_9,tag_43_10,tag_43_11,tag_43_12,tag_43_13,tag_43_14,
      tag_43_15,tag_43_16,tag_43_17,tag_43_18,tag_43_19,tag_43_20,tag_43_21,by simp⟩
  · apply stay_all table43
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t43.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_43_8,stay_43_9,stay_43_10,stay_43_11,stay_43_12,stay_43_13,stay_43_14,
      stay_43_15,stay_43_16,stay_43_17,stay_43_18,stay_43_19,stay_43_20,stay_43_21,by simp⟩

theorem proved44 : r44.proved := by
  refine ⟨c44,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors44,?_,?_⟩,reduction44⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c44.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_44_8,tag_44_9,tag_44_10,tag_44_11,tag_44_12,tag_44_13,tag_44_14,
      tag_44_15,tag_44_16,tag_44_17,tag_44_18,tag_44_19,tag_44_20,tag_44_21,by simp⟩
  · apply stay_all table44
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t44.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_44_8,stay_44_9,stay_44_10,stay_44_11,stay_44_12,stay_44_13,stay_44_14,
      stay_44_15,stay_44_16,stay_44_17,stay_44_18,stay_44_19,stay_44_20,stay_44_21,by simp⟩

theorem proved45 : r45.proved := by
  refine ⟨c45,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors45,?_,?_⟩,reduction45⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c45.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_45_8,tag_45_9,tag_45_10,tag_45_11,tag_45_12,tag_45_13,tag_45_14,
      tag_45_15,tag_45_16,tag_45_17,tag_45_18,tag_45_19,tag_45_20,tag_45_21,by simp⟩
  · apply stay_all table45
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t45.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_45_8,stay_45_9,stay_45_10,stay_45_11,stay_45_12,stay_45_13,stay_45_14,
      stay_45_15,stay_45_16,stay_45_17,stay_45_18,stay_45_19,stay_45_20,stay_45_21,by simp⟩

theorem proved46 : r46.proved := by
  refine ⟨c46,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors46,?_,?_⟩,reduction46⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c46.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_46_8,tag_46_9,tag_46_10,tag_46_11,tag_46_12,tag_46_13,tag_46_14,
      tag_46_15,tag_46_16,tag_46_17,tag_46_18,tag_46_19,tag_46_20,tag_46_21,by simp⟩
  · apply stay_all table46
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t46.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_46_8,stay_46_9,stay_46_10,stay_46_11,stay_46_12,stay_46_13,stay_46_14,
      stay_46_15,stay_46_16,stay_46_17,stay_46_18,stay_46_19,stay_46_20,stay_46_21,by simp⟩

theorem proved47 : r47.proved := by
  refine ⟨c47,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors47,?_,?_⟩,reduction47⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c47.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_47_8,tag_47_9,tag_47_10,tag_47_11,tag_47_12,tag_47_13,tag_47_14,
      tag_47_15,tag_47_16,tag_47_17,tag_47_18,tag_47_19,tag_47_20,tag_47_21,by simp⟩
  · apply stay_all table47
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t47.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_47_8,stay_47_9,stay_47_10,stay_47_11,stay_47_12,stay_47_13,stay_47_14,
      stay_47_15,stay_47_16,stay_47_17,stay_47_18,stay_47_19,stay_47_20,stay_47_21,by simp⟩

theorem proved48 : r48.proved := by
  refine ⟨c48,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors48,?_,?_⟩,reduction48⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c48.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_48_8,tag_48_9,tag_48_10,tag_48_11,tag_48_12,tag_48_13,tag_48_14,
      tag_48_15,tag_48_16,tag_48_17,tag_48_18,tag_48_19,tag_48_20,tag_48_21,by simp⟩
  · apply stay_all table48
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t48.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_48_8,stay_48_9,stay_48_10,stay_48_11,stay_48_12,stay_48_13,stay_48_14,
      stay_48_15,stay_48_16,stay_48_17,stay_48_18,stay_48_19,stay_48_20,stay_48_21,by simp⟩

theorem proved49 : r49.proved := by
  refine ⟨c49,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors49,?_,?_⟩,reduction49⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c49.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_49_8,tag_49_9,tag_49_10,tag_49_11,tag_49_12,tag_49_13,tag_49_14,
      tag_49_15,tag_49_16,tag_49_17,tag_49_18,tag_49_19,tag_49_20,tag_49_21,by simp⟩
  · apply stay_all table49
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t49.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_49_8,stay_49_9,stay_49_10,stay_49_11,stay_49_12,stay_49_13,stay_49_14,
      stay_49_15,stay_49_16,stay_49_17,stay_49_18,stay_49_19,stay_49_20,stay_49_21,by simp⟩

theorem proved50 : r50.proved := by
  refine ⟨c50,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors50,?_,?_⟩,reduction50⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c50.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_50_8,tag_50_9,tag_50_10,tag_50_11,tag_50_12,tag_50_13,tag_50_14,
      tag_50_15,tag_50_16,tag_50_17,tag_50_18,tag_50_19,tag_50_20,tag_50_21,by simp⟩
  · apply stay_all table50
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t50.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_50_8,stay_50_9,stay_50_10,stay_50_11,stay_50_12,stay_50_13,stay_50_14,
      stay_50_15,stay_50_16,stay_50_17,stay_50_18,stay_50_19,stay_50_20,stay_50_21,by simp⟩

theorem proved51 : r51.proved := by
  refine ⟨c51,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,vectors51,?_,?_⟩,reduction51⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c51.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_51_8,tag_51_9,tag_51_10,tag_51_11,tag_51_12,tag_51_13,tag_51_14,
      tag_51_15,tag_51_16,tag_51_17,tag_51_18,tag_51_19,tag_51_20,tag_51_21,by simp⟩
  · apply stay_all table51
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t51.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_51_8,stay_51_9,stay_51_10,stay_51_11,stay_51_12,stay_51_13,stay_51_14,
      stay_51_15,stay_51_16,stay_51_17,stay_51_18,stay_51_19,stay_51_20,stay_51_21,by simp⟩

theorem proved52 : r52.proved := by
  refine ⟨c52,⟨linesOK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,idleLines.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,vectors52,?_,?_⟩,reduction52⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], c52.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_52_8,tag_52_9,tag_52_10,tag_52_11,tag_52_12,tag_52_13,tag_52_14,
      tag_52_15,tag_52_16,tag_52_17,tag_52_18,tag_52_19,tag_52_20,tag_52_21,by simp⟩
  · apply stay_all table52
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], t52.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_52_8,stay_52_9,stay_52_10,stay_52_11,stay_52_12,stay_52_13,stay_52_14,
      stay_52_15,stay_52_16,stay_52_17,stay_52_18,stay_52_19,stay_52_20,stay_52_21,by simp⟩

theorem allRates : ∀ r ∈ rates, r.proved := by
  simp only [rates,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨proved0,proved1,proved2,proved3,proved4,proved5,proved6,
      proved7,proved8,proved9,proved10,proved11,proved12,proved13,
      proved14,proved15,proved16,proved17,proved18,proved19,proved20,
      proved21,proved22,proved23,proved24,proved25,proved26,proved27,
      proved28,proved29,proved30,proved31,proved32,proved33,proved34,
      proved35,proved36,proved37,proved38,proved39,proved40,proved41,
      proved42,proved43,proved44,proved45,proved46,proved47,proved48,
      proved49,proved50,proved51,proved52,by simp⟩

#print axioms allRates
end Erdos151.Cap21.Limit.Maximum
