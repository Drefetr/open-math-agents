import Order67ThirteenHighElevenCheckedProfile
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankElevenLowWord
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile61N8190 : Certificate := {
  graph := #[4096, 6144, 6144, 1536, 1536, 384, 384, 96, 96, 24, 24, 6, 7]
  nines := 8190
  base := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  credits := #[0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4]
  probes := #[
    [],
    [⟨6264,11,1,[(2,1),(7,1),(8,1),(9,1),(10,1)]⟩,⟨6552,11,1,[(2,1),(5,1),(6,1),(9,1),(10,1)]⟩,⟨7776,11,1,[(2,1),(3,1),(4,1),(7,1),(8,1)]⟩,⟨8064,11,1,[(2,1),(3,1),(4,1),(5,1),(6,1)]⟩],
    [⟨6264,11,1,[(1,1),(7,1),(8,1),(9,1),(10,1)]⟩,⟨6552,11,1,[(1,1),(5,1),(6,1),(9,1),(10,1)]⟩,⟨7776,11,1,[(1,1),(3,1),(4,1),(7,1),(8,1)]⟩,⟨8064,11,1,[(1,1),(3,1),(4,1),(5,1),(6,1)]⟩],
    [⟨1638,11,1,[(4,1),(7,1),(8,1),(11,1),(12,1)]⟩,⟨1926,11,1,[(4,1),(5,1),(6,1),(11,1),(12,1)]⟩,⟨7776,11,1,[(1,1),(2,1),(4,1),(7,1),(8,1)]⟩,⟨8064,11,1,[(1,1),(2,1),(4,1),(5,1),(6,1)]⟩],
    [⟨1638,11,1,[(3,1),(7,1),(8,1),(11,1),(12,1)]⟩,⟨1926,11,1,[(3,1),(5,1),(6,1),(11,1),(12,1)]⟩,⟨7776,11,1,[(1,1),(2,1),(3,1),(7,1),(8,1)]⟩,⟨8064,11,1,[(1,1),(2,1),(3,1),(5,1),(6,1)]⟩],
    [⟨414,11,1,[(6,1),(9,1),(10,1),(11,1),(12,1)]⟩,⟨1926,11,1,[(3,1),(4,1),(6,1),(11,1),(12,1)]⟩,⟨6552,11,1,[(1,1),(2,1),(6,1),(9,1),(10,1)]⟩,⟨8064,11,1,[(1,1),(2,1),(3,1),(4,1),(6,1)]⟩],
    [⟨414,11,1,[(5,1),(9,1),(10,1),(11,1),(12,1)]⟩,⟨1926,11,1,[(3,1),(4,1),(5,1),(11,1),(12,1)]⟩,⟨6552,11,1,[(1,1),(2,1),(5,1),(9,1),(10,1)]⟩,⟨8064,11,1,[(1,1),(2,1),(3,1),(4,1),(5,1)]⟩],
    [⟨126,11,1,[(8,1),(9,1),(10,1),(11,1),(12,1)]⟩,⟨1638,11,1,[(3,1),(4,1),(8,1),(11,1),(12,1)]⟩,⟨6264,11,1,[(1,1),(2,1),(8,1),(9,1),(10,1)]⟩,⟨7776,11,1,[(1,1),(2,1),(3,1),(4,1),(8,1)]⟩],
    [⟨126,11,1,[(7,1),(9,1),(10,1),(11,1),(12,1)]⟩,⟨1638,11,1,[(3,1),(4,1),(7,1),(11,1),(12,1)]⟩,⟨6264,11,1,[(1,1),(2,1),(7,1),(9,1),(10,1)]⟩,⟨7776,11,1,[(1,1),(2,1),(3,1),(4,1),(7,1)]⟩],
    [⟨126,11,1,[(7,1),(8,1),(10,1),(11,1),(12,1)]⟩,⟨414,11,1,[(5,1),(6,1),(10,1),(11,1),(12,1)]⟩,⟨6264,11,1,[(1,1),(2,1),(7,1),(8,1),(10,1)]⟩,⟨6552,11,1,[(1,1),(2,1),(5,1),(6,1),(10,1)]⟩],
    [⟨126,11,1,[(7,1),(8,1),(9,1),(11,1),(12,1)]⟩,⟨414,11,1,[(5,1),(6,1),(9,1),(11,1),(12,1)]⟩,⟨6264,11,1,[(1,1),(2,1),(7,1),(8,1),(9,1)]⟩,⟨6552,11,1,[(1,1),(2,1),(5,1),(6,1),(9,1)]⟩],
    [⟨126,11,1,[(7,1),(8,1),(9,1),(10,1),(12,1)]⟩,⟨414,11,1,[(5,1),(6,1),(9,1),(10,1),(12,1)]⟩,⟨1638,11,1,[(3,1),(4,1),(7,1),(8,1),(12,1)]⟩,⟨1926,11,1,[(3,1),(4,1),(5,1),(6,1),(12,1)]⟩],
    [⟨31,10,1,[]⟩,⟨47,10,1,[]⟩,⟨55,10,1,[]⟩,⟨79,10,1,[]⟩,⟨87,10,1,[]⟩,⟨103,10,1,[]⟩,⟨126,11,1,[]⟩,⟨127,11,1,[]⟩,⟨143,10,1,[]⟩,⟨151,10,1,[]⟩,⟨271,10,1,[]⟩,⟨279,10,1,[]⟩,⟨391,10,1,[]⟩,⟨414,11,1,[]⟩,⟨415,11,1,[]⟩,⟨551,10,1,[]⟩,⟨583,10,1,[]⟩,⟨647,10,1,[]⟩,⟨775,10,1,[]⟩,⟨1063,10,1,[]⟩,⟨1095,10,1,[]⟩,⟨1159,10,1,[]⟩,⟨1287,10,1,[]⟩,⟨1543,10,1,[]⟩,⟨1638,11,1,[]⟩,⟨1639,11,1,[]⟩,⟨1926,11,1,[]⟩,⟨1927,11,1,[]⟩]]
  cap := 1
}

private theorem profile61N8190_block_0 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (0+k) && rowsCover profile61N8190 (0+k)) = true := by decide +kernel

private theorem profile61N8190_block_1 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (128+k) && rowsCover profile61N8190 (128+k)) = true := by decide +kernel

private theorem profile61N8190_block_2 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (256+k) && rowsCover profile61N8190 (256+k)) = true := by decide +kernel

private theorem profile61N8190_block_3 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (384+k) && rowsCover profile61N8190 (384+k)) = true := by decide +kernel

private theorem profile61N8190_block_4 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (512+k) && rowsCover profile61N8190 (512+k)) = true := by decide +kernel

private theorem profile61N8190_block_5 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (640+k) && rowsCover profile61N8190 (640+k)) = true := by decide +kernel

private theorem profile61N8190_block_6 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (768+k) && rowsCover profile61N8190 (768+k)) = true := by decide +kernel

private theorem profile61N8190_block_7 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (896+k) && rowsCover profile61N8190 (896+k)) = true := by decide +kernel

private theorem profile61N8190_block_8 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1024+k) && rowsCover profile61N8190 (1024+k)) = true := by decide +kernel

private theorem profile61N8190_block_9 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1152+k) && rowsCover profile61N8190 (1152+k)) = true := by decide +kernel

private theorem profile61N8190_block_10 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1280+k) && rowsCover profile61N8190 (1280+k)) = true := by decide +kernel

private theorem profile61N8190_block_11 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1408+k) && rowsCover profile61N8190 (1408+k)) = true := by decide +kernel

private theorem profile61N8190_block_12 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1536+k) && rowsCover profile61N8190 (1536+k)) = true := by decide +kernel

private theorem profile61N8190_block_13 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1664+k) && rowsCover profile61N8190 (1664+k)) = true := by decide +kernel

private theorem profile61N8190_block_14 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1792+k) && rowsCover profile61N8190 (1792+k)) = true := by decide +kernel

private theorem profile61N8190_block_15 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (1920+k) && rowsCover profile61N8190 (1920+k)) = true := by decide +kernel

private theorem profile61N8190_block_16 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2048+k) && rowsCover profile61N8190 (2048+k)) = true := by decide +kernel

private theorem profile61N8190_block_17 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2176+k) && rowsCover profile61N8190 (2176+k)) = true := by decide +kernel

private theorem profile61N8190_block_18 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2304+k) && rowsCover profile61N8190 (2304+k)) = true := by decide +kernel

private theorem profile61N8190_block_19 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2432+k) && rowsCover profile61N8190 (2432+k)) = true := by decide +kernel

private theorem profile61N8190_block_20 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2560+k) && rowsCover profile61N8190 (2560+k)) = true := by decide +kernel

private theorem profile61N8190_block_21 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2688+k) && rowsCover profile61N8190 (2688+k)) = true := by decide +kernel

private theorem profile61N8190_block_22 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2816+k) && rowsCover profile61N8190 (2816+k)) = true := by decide +kernel

private theorem profile61N8190_block_23 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (2944+k) && rowsCover profile61N8190 (2944+k)) = true := by decide +kernel

private theorem profile61N8190_block_24 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3072+k) && rowsCover profile61N8190 (3072+k)) = true := by decide +kernel

private theorem profile61N8190_block_25 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3200+k) && rowsCover profile61N8190 (3200+k)) = true := by decide +kernel

private theorem profile61N8190_block_26 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3328+k) && rowsCover profile61N8190 (3328+k)) = true := by decide +kernel

private theorem profile61N8190_block_27 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3456+k) && rowsCover profile61N8190 (3456+k)) = true := by decide +kernel

private theorem profile61N8190_block_28 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3584+k) && rowsCover profile61N8190 (3584+k)) = true := by decide +kernel

private theorem profile61N8190_block_29 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3712+k) && rowsCover profile61N8190 (3712+k)) = true := by decide +kernel

private theorem profile61N8190_block_30 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3840+k) && rowsCover profile61N8190 (3840+k)) = true := by decide +kernel

private theorem profile61N8190_block_31 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (3968+k) && rowsCover profile61N8190 (3968+k)) = true := by decide +kernel

private theorem profile61N8190_block_32 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4096+k) && rowsCover profile61N8190 (4096+k)) = true := by decide +kernel

private theorem profile61N8190_block_33 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4224+k) && rowsCover profile61N8190 (4224+k)) = true := by decide +kernel

private theorem profile61N8190_block_34 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4352+k) && rowsCover profile61N8190 (4352+k)) = true := by decide +kernel

private theorem profile61N8190_block_35 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4480+k) && rowsCover profile61N8190 (4480+k)) = true := by decide +kernel

private theorem profile61N8190_block_36 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4608+k) && rowsCover profile61N8190 (4608+k)) = true := by decide +kernel

private theorem profile61N8190_block_37 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4736+k) && rowsCover profile61N8190 (4736+k)) = true := by decide +kernel

private theorem profile61N8190_block_38 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4864+k) && rowsCover profile61N8190 (4864+k)) = true := by decide +kernel

private theorem profile61N8190_block_39 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (4992+k) && rowsCover profile61N8190 (4992+k)) = true := by decide +kernel

private theorem profile61N8190_block_40 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (5120+k) && rowsCover profile61N8190 (5120+k)) = true := by decide +kernel

private theorem profile61N8190_block_41 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (5248+k) && rowsCover profile61N8190 (5248+k)) = true := by decide +kernel

private theorem profile61N8190_block_42 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (5376+k) && rowsCover profile61N8190 (5376+k)) = true := by decide +kernel

private theorem profile61N8190_block_43 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (5504+k) && rowsCover profile61N8190 (5504+k)) = true := by decide +kernel

private theorem profile61N8190_block_44 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (5632+k) && rowsCover profile61N8190 (5632+k)) = true := by decide +kernel

private theorem profile61N8190_block_45 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (5760+k) && rowsCover profile61N8190 (5760+k)) = true := by decide +kernel

private theorem profile61N8190_block_46 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (5888+k) && rowsCover profile61N8190 (5888+k)) = true := by decide +kernel

private theorem profile61N8190_block_47 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6016+k) && rowsCover profile61N8190 (6016+k)) = true := by decide +kernel

private theorem profile61N8190_block_48 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6144+k) && rowsCover profile61N8190 (6144+k)) = true := by decide +kernel

private theorem profile61N8190_block_49 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6272+k) && rowsCover profile61N8190 (6272+k)) = true := by decide +kernel

private theorem profile61N8190_block_50 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6400+k) && rowsCover profile61N8190 (6400+k)) = true := by decide +kernel

private theorem profile61N8190_block_51 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6528+k) && rowsCover profile61N8190 (6528+k)) = true := by decide +kernel

private theorem profile61N8190_block_52 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6656+k) && rowsCover profile61N8190 (6656+k)) = true := by decide +kernel

private theorem profile61N8190_block_53 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6784+k) && rowsCover profile61N8190 (6784+k)) = true := by decide +kernel

private theorem profile61N8190_block_54 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (6912+k) && rowsCover profile61N8190 (6912+k)) = true := by decide +kernel

private theorem profile61N8190_block_55 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7040+k) && rowsCover profile61N8190 (7040+k)) = true := by decide +kernel

private theorem profile61N8190_block_56 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7168+k) && rowsCover profile61N8190 (7168+k)) = true := by decide +kernel

private theorem profile61N8190_block_57 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7296+k) && rowsCover profile61N8190 (7296+k)) = true := by decide +kernel

private theorem profile61N8190_block_58 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7424+k) && rowsCover profile61N8190 (7424+k)) = true := by decide +kernel

private theorem profile61N8190_block_59 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7552+k) && rowsCover profile61N8190 (7552+k)) = true := by decide +kernel

private theorem profile61N8190_block_60 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7680+k) && rowsCover profile61N8190 (7680+k)) = true := by decide +kernel

private theorem profile61N8190_block_61 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7808+k) && rowsCover profile61N8190 (7808+k)) = true := by decide +kernel

private theorem profile61N8190_block_62 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (7936+k) && rowsCover profile61N8190 (7936+k)) = true := by decide +kernel

private theorem profile61N8190_block_63 : (List.range 128).all (fun k =>
    lowMaskOK profile61N8190 (8064+k) && rowsCover profile61N8190 (8064+k)) = true := by decide +kernel

private theorem profile61N8190_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK profile61N8190 m = true ∧ rowsCover profile61N8190 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK profile61N8190 (128*i+j) &&
        rowsCover profile61N8190 (128*i+j)) = true := by
    interval_cases i
    · exact profile61N8190_block_0
    · exact profile61N8190_block_1
    · exact profile61N8190_block_2
    · exact profile61N8190_block_3
    · exact profile61N8190_block_4
    · exact profile61N8190_block_5
    · exact profile61N8190_block_6
    · exact profile61N8190_block_7
    · exact profile61N8190_block_8
    · exact profile61N8190_block_9
    · exact profile61N8190_block_10
    · exact profile61N8190_block_11
    · exact profile61N8190_block_12
    · exact profile61N8190_block_13
    · exact profile61N8190_block_14
    · exact profile61N8190_block_15
    · exact profile61N8190_block_16
    · exact profile61N8190_block_17
    · exact profile61N8190_block_18
    · exact profile61N8190_block_19
    · exact profile61N8190_block_20
    · exact profile61N8190_block_21
    · exact profile61N8190_block_22
    · exact profile61N8190_block_23
    · exact profile61N8190_block_24
    · exact profile61N8190_block_25
    · exact profile61N8190_block_26
    · exact profile61N8190_block_27
    · exact profile61N8190_block_28
    · exact profile61N8190_block_29
    · exact profile61N8190_block_30
    · exact profile61N8190_block_31
    · exact profile61N8190_block_32
    · exact profile61N8190_block_33
    · exact profile61N8190_block_34
    · exact profile61N8190_block_35
    · exact profile61N8190_block_36
    · exact profile61N8190_block_37
    · exact profile61N8190_block_38
    · exact profile61N8190_block_39
    · exact profile61N8190_block_40
    · exact profile61N8190_block_41
    · exact profile61N8190_block_42
    · exact profile61N8190_block_43
    · exact profile61N8190_block_44
    · exact profile61N8190_block_45
    · exact profile61N8190_block_46
    · exact profile61N8190_block_47
    · exact profile61N8190_block_48
    · exact profile61N8190_block_49
    · exact profile61N8190_block_50
    · exact profile61N8190_block_51
    · exact profile61N8190_block_52
    · exact profile61N8190_block_53
    · exact profile61N8190_block_54
    · exact profile61N8190_block_55
    · exact profile61N8190_block_56
    · exact profile61N8190_block_57
    · exact profile61N8190_block_58
    · exact profile61N8190_block_59
    · exact profile61N8190_block_60
    · exact profile61N8190_block_61
    · exact profile61N8190_block_62
    · exact profile61N8190_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

theorem profile61N8190_checked : CheckedProfile profile61N8190 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,fun _ hs => profile61N8190_all_masks hs,by decide +kernel⟩
  have h : ∀ i : Fin 13, ((profile61N8190.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms profile61N8190_checked
end Erdos151.Order67.RankElevenLowWord
