import Order67ThirteenHighElevenCheckedProfile
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankElevenLowWord
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile64N8184 : Certificate := {
  graph := #[6144, 6144, 6144, 1536, 1536, 384, 384, 96, 96, 24, 24, 7, 7]
  nines := 8184
  base := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  credits := #[0, 0, 0, 20, 20, 20, 20, 20, 20, 20, 20, 16, 16]
  probes := #[
    [],
    [],
    [],
    [⟨7776,11,4,[(0,4),(1,4),(2,4),(4,4),(7,4),(8,4)]⟩,⟨8064,11,4,[(0,4),(1,4),(2,4),(4,4),(5,4),(6,4)]⟩],
    [⟨7776,11,4,[(0,4),(1,4),(2,4),(3,4),(7,4),(8,4)]⟩,⟨8064,11,4,[(0,4),(1,4),(2,4),(3,4),(5,4),(6,4)]⟩],
    [⟨6552,11,4,[(0,4),(1,4),(2,4),(6,4),(9,4),(10,4)]⟩,⟨8064,11,4,[(0,4),(1,4),(2,4),(3,4),(4,4),(6,4)]⟩],
    [⟨6552,11,4,[(0,4),(1,4),(2,4),(5,4),(9,4),(10,4)]⟩,⟨8064,11,4,[(0,4),(1,4),(2,4),(3,4),(4,4),(5,4)]⟩],
    [⟨6264,11,4,[(0,4),(1,4),(2,4),(8,4),(9,4),(10,4)]⟩,⟨7776,11,4,[(0,4),(1,4),(2,4),(3,4),(4,4),(8,4)]⟩],
    [⟨6264,11,4,[(0,4),(1,4),(2,4),(7,4),(9,4),(10,4)]⟩,⟨7776,11,4,[(0,4),(1,4),(2,4),(3,4),(4,4),(7,4)]⟩],
    [⟨6264,11,4,[(0,4),(1,4),(2,4),(7,4),(8,4),(10,4)]⟩,⟨6552,11,4,[(0,4),(1,4),(2,4),(5,4),(6,4),(10,4)]⟩],
    [⟨6264,11,4,[(0,4),(1,4),(2,4),(7,4),(8,4),(9,4)]⟩,⟨6552,11,4,[(0,4),(1,4),(2,4),(5,4),(6,4),(9,4)]⟩],
    [⟨127,11,4,[(7,4),(8,4),(9,4),(10,4),(12,4)]⟩,⟨415,11,4,[(5,4),(6,4),(9,4),(10,4),(12,4)]⟩,⟨1639,11,4,[(3,4),(4,4),(7,4),(8,4),(12,4)]⟩,⟨1927,11,4,[(3,4),(4,4),(5,4),(6,4),(12,4)]⟩],
    [⟨127,11,4,[(7,4),(8,4),(9,4),(10,4),(11,4)]⟩,⟨415,11,4,[(5,4),(6,4),(9,4),(10,4),(11,4)]⟩,⟨1639,11,4,[(3,4),(4,4),(7,4),(8,4),(11,4)]⟩,⟨1927,11,4,[(3,4),(4,4),(5,4),(6,4),(11,4)]⟩]]
  cap := 5
}

private theorem profile64N8184_block_0 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (0+k) && rowsCover profile64N8184 (0+k)) = true := by decide +kernel

private theorem profile64N8184_block_1 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (128+k) && rowsCover profile64N8184 (128+k)) = true := by decide +kernel

private theorem profile64N8184_block_2 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (256+k) && rowsCover profile64N8184 (256+k)) = true := by decide +kernel

private theorem profile64N8184_block_3 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (384+k) && rowsCover profile64N8184 (384+k)) = true := by decide +kernel

private theorem profile64N8184_block_4 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (512+k) && rowsCover profile64N8184 (512+k)) = true := by decide +kernel

private theorem profile64N8184_block_5 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (640+k) && rowsCover profile64N8184 (640+k)) = true := by decide +kernel

private theorem profile64N8184_block_6 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (768+k) && rowsCover profile64N8184 (768+k)) = true := by decide +kernel

private theorem profile64N8184_block_7 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (896+k) && rowsCover profile64N8184 (896+k)) = true := by decide +kernel

private theorem profile64N8184_block_8 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1024+k) && rowsCover profile64N8184 (1024+k)) = true := by decide +kernel

private theorem profile64N8184_block_9 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1152+k) && rowsCover profile64N8184 (1152+k)) = true := by decide +kernel

private theorem profile64N8184_block_10 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1280+k) && rowsCover profile64N8184 (1280+k)) = true := by decide +kernel

private theorem profile64N8184_block_11 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1408+k) && rowsCover profile64N8184 (1408+k)) = true := by decide +kernel

private theorem profile64N8184_block_12 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1536+k) && rowsCover profile64N8184 (1536+k)) = true := by decide +kernel

private theorem profile64N8184_block_13 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1664+k) && rowsCover profile64N8184 (1664+k)) = true := by decide +kernel

private theorem profile64N8184_block_14 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1792+k) && rowsCover profile64N8184 (1792+k)) = true := by decide +kernel

private theorem profile64N8184_block_15 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (1920+k) && rowsCover profile64N8184 (1920+k)) = true := by decide +kernel

private theorem profile64N8184_block_16 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2048+k) && rowsCover profile64N8184 (2048+k)) = true := by decide +kernel

private theorem profile64N8184_block_17 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2176+k) && rowsCover profile64N8184 (2176+k)) = true := by decide +kernel

private theorem profile64N8184_block_18 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2304+k) && rowsCover profile64N8184 (2304+k)) = true := by decide +kernel

private theorem profile64N8184_block_19 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2432+k) && rowsCover profile64N8184 (2432+k)) = true := by decide +kernel

private theorem profile64N8184_block_20 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2560+k) && rowsCover profile64N8184 (2560+k)) = true := by decide +kernel

private theorem profile64N8184_block_21 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2688+k) && rowsCover profile64N8184 (2688+k)) = true := by decide +kernel

private theorem profile64N8184_block_22 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2816+k) && rowsCover profile64N8184 (2816+k)) = true := by decide +kernel

private theorem profile64N8184_block_23 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (2944+k) && rowsCover profile64N8184 (2944+k)) = true := by decide +kernel

private theorem profile64N8184_block_24 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3072+k) && rowsCover profile64N8184 (3072+k)) = true := by decide +kernel

private theorem profile64N8184_block_25 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3200+k) && rowsCover profile64N8184 (3200+k)) = true := by decide +kernel

private theorem profile64N8184_block_26 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3328+k) && rowsCover profile64N8184 (3328+k)) = true := by decide +kernel

private theorem profile64N8184_block_27 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3456+k) && rowsCover profile64N8184 (3456+k)) = true := by decide +kernel

private theorem profile64N8184_block_28 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3584+k) && rowsCover profile64N8184 (3584+k)) = true := by decide +kernel

private theorem profile64N8184_block_29 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3712+k) && rowsCover profile64N8184 (3712+k)) = true := by decide +kernel

private theorem profile64N8184_block_30 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3840+k) && rowsCover profile64N8184 (3840+k)) = true := by decide +kernel

private theorem profile64N8184_block_31 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (3968+k) && rowsCover profile64N8184 (3968+k)) = true := by decide +kernel

private theorem profile64N8184_block_32 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4096+k) && rowsCover profile64N8184 (4096+k)) = true := by decide +kernel

private theorem profile64N8184_block_33 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4224+k) && rowsCover profile64N8184 (4224+k)) = true := by decide +kernel

private theorem profile64N8184_block_34 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4352+k) && rowsCover profile64N8184 (4352+k)) = true := by decide +kernel

private theorem profile64N8184_block_35 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4480+k) && rowsCover profile64N8184 (4480+k)) = true := by decide +kernel

private theorem profile64N8184_block_36 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4608+k) && rowsCover profile64N8184 (4608+k)) = true := by decide +kernel

private theorem profile64N8184_block_37 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4736+k) && rowsCover profile64N8184 (4736+k)) = true := by decide +kernel

private theorem profile64N8184_block_38 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4864+k) && rowsCover profile64N8184 (4864+k)) = true := by decide +kernel

private theorem profile64N8184_block_39 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (4992+k) && rowsCover profile64N8184 (4992+k)) = true := by decide +kernel

private theorem profile64N8184_block_40 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (5120+k) && rowsCover profile64N8184 (5120+k)) = true := by decide +kernel

private theorem profile64N8184_block_41 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (5248+k) && rowsCover profile64N8184 (5248+k)) = true := by decide +kernel

private theorem profile64N8184_block_42 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (5376+k) && rowsCover profile64N8184 (5376+k)) = true := by decide +kernel

private theorem profile64N8184_block_43 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (5504+k) && rowsCover profile64N8184 (5504+k)) = true := by decide +kernel

private theorem profile64N8184_block_44 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (5632+k) && rowsCover profile64N8184 (5632+k)) = true := by decide +kernel

private theorem profile64N8184_block_45 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (5760+k) && rowsCover profile64N8184 (5760+k)) = true := by decide +kernel

private theorem profile64N8184_block_46 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (5888+k) && rowsCover profile64N8184 (5888+k)) = true := by decide +kernel

private theorem profile64N8184_block_47 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6016+k) && rowsCover profile64N8184 (6016+k)) = true := by decide +kernel

private theorem profile64N8184_block_48 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6144+k) && rowsCover profile64N8184 (6144+k)) = true := by decide +kernel

private theorem profile64N8184_block_49 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6272+k) && rowsCover profile64N8184 (6272+k)) = true := by decide +kernel

private theorem profile64N8184_block_50 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6400+k) && rowsCover profile64N8184 (6400+k)) = true := by decide +kernel

private theorem profile64N8184_block_51 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6528+k) && rowsCover profile64N8184 (6528+k)) = true := by decide +kernel

private theorem profile64N8184_block_52 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6656+k) && rowsCover profile64N8184 (6656+k)) = true := by decide +kernel

private theorem profile64N8184_block_53 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6784+k) && rowsCover profile64N8184 (6784+k)) = true := by decide +kernel

private theorem profile64N8184_block_54 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (6912+k) && rowsCover profile64N8184 (6912+k)) = true := by decide +kernel

private theorem profile64N8184_block_55 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7040+k) && rowsCover profile64N8184 (7040+k)) = true := by decide +kernel

private theorem profile64N8184_block_56 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7168+k) && rowsCover profile64N8184 (7168+k)) = true := by decide +kernel

private theorem profile64N8184_block_57 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7296+k) && rowsCover profile64N8184 (7296+k)) = true := by decide +kernel

private theorem profile64N8184_block_58 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7424+k) && rowsCover profile64N8184 (7424+k)) = true := by decide +kernel

private theorem profile64N8184_block_59 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7552+k) && rowsCover profile64N8184 (7552+k)) = true := by decide +kernel

private theorem profile64N8184_block_60 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7680+k) && rowsCover profile64N8184 (7680+k)) = true := by decide +kernel

private theorem profile64N8184_block_61 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7808+k) && rowsCover profile64N8184 (7808+k)) = true := by decide +kernel

private theorem profile64N8184_block_62 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (7936+k) && rowsCover profile64N8184 (7936+k)) = true := by decide +kernel

private theorem profile64N8184_block_63 : (List.range 128).all (fun k =>
    lowMaskOK profile64N8184 (8064+k) && rowsCover profile64N8184 (8064+k)) = true := by decide +kernel

private theorem profile64N8184_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK profile64N8184 m = true ∧ rowsCover profile64N8184 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK profile64N8184 (128*i+j) &&
        rowsCover profile64N8184 (128*i+j)) = true := by
    interval_cases i
    · exact profile64N8184_block_0
    · exact profile64N8184_block_1
    · exact profile64N8184_block_2
    · exact profile64N8184_block_3
    · exact profile64N8184_block_4
    · exact profile64N8184_block_5
    · exact profile64N8184_block_6
    · exact profile64N8184_block_7
    · exact profile64N8184_block_8
    · exact profile64N8184_block_9
    · exact profile64N8184_block_10
    · exact profile64N8184_block_11
    · exact profile64N8184_block_12
    · exact profile64N8184_block_13
    · exact profile64N8184_block_14
    · exact profile64N8184_block_15
    · exact profile64N8184_block_16
    · exact profile64N8184_block_17
    · exact profile64N8184_block_18
    · exact profile64N8184_block_19
    · exact profile64N8184_block_20
    · exact profile64N8184_block_21
    · exact profile64N8184_block_22
    · exact profile64N8184_block_23
    · exact profile64N8184_block_24
    · exact profile64N8184_block_25
    · exact profile64N8184_block_26
    · exact profile64N8184_block_27
    · exact profile64N8184_block_28
    · exact profile64N8184_block_29
    · exact profile64N8184_block_30
    · exact profile64N8184_block_31
    · exact profile64N8184_block_32
    · exact profile64N8184_block_33
    · exact profile64N8184_block_34
    · exact profile64N8184_block_35
    · exact profile64N8184_block_36
    · exact profile64N8184_block_37
    · exact profile64N8184_block_38
    · exact profile64N8184_block_39
    · exact profile64N8184_block_40
    · exact profile64N8184_block_41
    · exact profile64N8184_block_42
    · exact profile64N8184_block_43
    · exact profile64N8184_block_44
    · exact profile64N8184_block_45
    · exact profile64N8184_block_46
    · exact profile64N8184_block_47
    · exact profile64N8184_block_48
    · exact profile64N8184_block_49
    · exact profile64N8184_block_50
    · exact profile64N8184_block_51
    · exact profile64N8184_block_52
    · exact profile64N8184_block_53
    · exact profile64N8184_block_54
    · exact profile64N8184_block_55
    · exact profile64N8184_block_56
    · exact profile64N8184_block_57
    · exact profile64N8184_block_58
    · exact profile64N8184_block_59
    · exact profile64N8184_block_60
    · exact profile64N8184_block_61
    · exact profile64N8184_block_62
    · exact profile64N8184_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

theorem profile64N8184_checked : CheckedProfile profile64N8184 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,fun _ hs => profile64N8184_all_masks hs,by decide +kernel⟩
  have h : ∀ i : Fin 13, ((profile64N8184.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms profile64N8184_checked
end Erdos151.Order67.RankElevenLowWord
