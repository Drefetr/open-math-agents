import Order67ThirteenHighElevenCheckedProfile
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankElevenLowWord
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile5843540N7679 : Certificate := {
  graph := #[4352, 4352, 2176, 2176, 1088, 1088, 48, 12, 3, 7168, 560, 524, 515]
  nines := 7679
  base := #[2, 2, 3, 2, 2, 2, 5, 5, 4, 0, 0, 0, 0]
  credits := #[55, 55, 50, 55, 55, 55, 40, 40, 45, 0, 44, 43, 38]
  probes := #[
    [⟨4412,11,11,[(1,11),(6,11),(7,11),(10,11),(11,11)]⟩,⟨5452,11,11,[(1,11),(4,11),(5,11),(7,11),(11,11)]⟩,⟨6576,11,11,[(1,11),(2,11),(3,11),(6,11),(10,11)]⟩],
    [⟨4412,11,11,[(0,11),(6,11),(7,11),(10,11),(11,11)]⟩,⟨5452,11,11,[(0,11),(4,11),(5,11),(7,11),(11,11)]⟩,⟨6576,11,11,[(0,11),(2,11),(3,11),(6,11),(10,11)]⟩],
    [⟨2227,11,10,[(3,10),(6,10),(8,10),(10,10),(12,10)]⟩,⟨3267,11,10,[(3,10),(4,10),(5,10),(8,10),(12,10)]⟩,⟨6576,11,10,[(0,10),(1,10),(3,10),(6,10),(10,10)]⟩],
    [⟨2227,11,11,[(2,11),(6,11),(8,11),(10,11),(12,11)]⟩,⟨3267,11,11,[(2,11),(4,11),(5,11),(8,11),(12,11)]⟩,⟨6576,11,11,[(0,11),(1,11),(2,11),(6,11),(10,11)]⟩],
    [⟨1103,11,11,[(5,11),(7,11),(8,11),(11,11),(12,11)]⟩,⟨3267,11,11,[(2,11),(3,11),(5,11),(8,11),(12,11)]⟩,⟨5452,11,11,[(0,11),(1,11),(5,11),(7,11),(11,11)]⟩],
    [⟨1103,11,11,[(4,11),(7,11),(8,11),(11,11),(12,11)]⟩,⟨3267,11,11,[(2,11),(3,11),(4,11),(8,11),(12,11)]⟩,⟨5452,11,11,[(0,11),(1,11),(4,11),(7,11),(11,11)]⟩],
    [⟨63,11,8,[(7,8),(8,8),(10,8),(11,8),(12,8)]⟩,⟨2227,11,8,[(2,8),(3,8),(8,8),(10,8),(12,8)]⟩,⟨4412,11,8,[(0,8),(1,8),(7,8),(10,8),(11,8)]⟩,⟨6576,11,8,[(0,8),(1,8),(2,8),(3,8),(10,8)]⟩],
    [⟨63,11,8,[(6,8),(8,8),(10,8),(11,8),(12,8)]⟩,⟨1103,11,8,[(4,8),(5,8),(8,8),(11,8),(12,8)]⟩,⟨4412,11,8,[(0,8),(1,8),(6,8),(10,8),(11,8)]⟩,⟨5452,11,8,[(0,8),(1,8),(4,8),(5,8),(11,8)]⟩],
    [⟨63,11,9,[(6,9),(7,9),(10,9),(11,9),(12,9)]⟩,⟨1103,11,9,[(4,9),(5,9),(7,9),(11,9),(12,9)]⟩,⟨2227,11,9,[(2,9),(3,9),(6,9),(10,9),(12,9)]⟩,⟨3267,11,9,[(2,9),(3,9),(4,9),(5,9),(12,9)]⟩],
    [],
    [⟨63,11,13,[(6,7),(7,7),(8,7),(11,6),(12,6)]⟩,⟨565,10,11,[(1,2),(6,11),(7,3),(8,4),(11,8),(12,7)]⟩,⟨566,10,11,[(3,2),(6,11),(7,5),(8,2),(11,6),(12,9)]⟩,⟨569,10,12,[(1,2),(2,2),(6,10),(7,4),(8,4),(11,8),(12,8)]⟩,⟨570,10,12,[(0,2),(2,2),(6,10),(7,4),(8,4),(11,8),(12,8)]⟩,⟨575,11,13,[(6,6),(7,6),(8,6),(11,6),(12,6)]⟩,⟨689,10,13,[(1,2),(2,3),(3,2),(6,11),(8,4),(11,6),(12,9)]⟩,⟨690,10,11,[(2,3),(3,2),(6,11),(8,2),(11,4),(12,9)]⟩,⟨820,10,11,[(0,2),(1,2),(6,11),(7,3),(11,8),(12,4)]⟩,⟨824,10,13,[(0,2),(1,2),(2,3),(6,11),(7,5),(11,8),(12,6)]⟩,⟨944,10,13,[(0,2),(1,2),(2,3),(3,2),(6,11),(11,6),(12,6)]⟩,⟨2227,11,13,[(2,6),(3,6),(6,7),(8,7),(12,6)]⟩,⟨4412,11,13,[(0,6),(1,6),(6,7),(7,7),(11,6)]⟩,⟨6576,11,13,[(0,6),(1,6),(2,6),(3,6),(6,7)]⟩],
    [⟨63,11,13,[(6,6),(7,7),(8,7),(10,7),(12,6)]⟩,⟨541,10,11,[(1,2),(6,2),(7,11),(8,4),(10,8),(12,7)]⟩,⟨542,10,11,[(0,2),(6,2),(7,11),(8,4),(10,8),(12,7)]⟩,⟨557,10,11,[(4,2),(6,4),(7,11),(8,2),(10,6),(12,9)]⟩,⟨558,10,11,[(4,2),(6,4),(7,11),(8,2),(10,7),(12,9)]⟩,⟨575,11,13,[(6,7),(7,7),(8,7),(10,7),(12,7)]⟩,⟨589,10,11,[(4,2),(5,2),(7,11),(8,2),(10,6),(12,9)]⟩,⟨590,10,13,[(0,2),(4,2),(5,2),(7,11),(8,4),(10,7),(12,9)]⟩,⟨796,10,11,[(0,2),(1,2),(6,2),(7,11),(10,8),(12,3)]⟩,⟨812,10,11,[(0,2),(1,2),(6,3),(7,11),(10,8),(12,4)]⟩,⟨844,10,13,[(0,2),(1,2),(4,2),(5,2),(7,11),(10,7),(12,6)]⟩,⟨1103,11,13,[(4,6),(5,6),(7,7),(8,7),(12,6)]⟩,⟨4412,11,13,[(0,6),(1,6),(6,6),(7,7),(10,7)]⟩,⟨5452,11,13,[(0,6),(1,6),(4,6),(5,6),(7,7)]⟩],
    [⟨63,11,13,[(6,6),(7,6),(8,7),(10,7),(11,7)]⟩,⟨535,10,10,[(3,1),(6,2),(7,4),(8,10),(10,7),(11,6)]⟩,⟨539,10,11,[(2,2),(5,1),(6,3),(7,4),(8,10),(10,7),(11,7)]⟩,⟨551,10,10,[(3,1),(6,2),(7,4),(8,10),(10,7),(11,6)]⟩,⟨555,10,11,[(4,2),(6,5),(7,2),(8,10),(10,7),(11,8)]⟩,⟨575,11,12,[(6,6),(7,6),(8,6),(10,6),(11,6)]⟩,⟨583,10,11,[(4,2),(5,2),(7,3),(8,11),(10,7),(11,8)]⟩,⟨587,10,12,[(2,3),(4,2),(5,2),(7,5),(8,11),(10,7),(11,8)]⟩,⟨659,10,12,[(2,2),(3,2),(5,2),(6,5),(8,10),(10,7),(11,6)]⟩,⟨675,10,12,[(2,3),(3,2),(4,1),(6,4),(8,11),(10,7),(11,6)]⟩,⟨707,10,13,[(2,3),(3,2),(4,2),(5,2),(8,11),(10,7),(11,7)]⟩,⟨1103,11,13,[(4,6),(5,6),(7,6),(8,7),(11,7)]⟩,⟨2227,11,13,[(2,6),(3,6),(6,6),(8,7),(10,7)]⟩,⟨3267,11,13,[(2,6),(3,6),(4,6),(5,6),(8,7)]⟩]]
  cap := 14
}

private theorem profile5843540N7679_block_0 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (0+k) && rowsCover profile5843540N7679 (0+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_1 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (128+k) && rowsCover profile5843540N7679 (128+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_2 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (256+k) && rowsCover profile5843540N7679 (256+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_3 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (384+k) && rowsCover profile5843540N7679 (384+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_4 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (512+k) && rowsCover profile5843540N7679 (512+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_5 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (640+k) && rowsCover profile5843540N7679 (640+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_6 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (768+k) && rowsCover profile5843540N7679 (768+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_7 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (896+k) && rowsCover profile5843540N7679 (896+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_8 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1024+k) && rowsCover profile5843540N7679 (1024+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_9 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1152+k) && rowsCover profile5843540N7679 (1152+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_10 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1280+k) && rowsCover profile5843540N7679 (1280+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_11 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1408+k) && rowsCover profile5843540N7679 (1408+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_12 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1536+k) && rowsCover profile5843540N7679 (1536+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_13 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1664+k) && rowsCover profile5843540N7679 (1664+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_14 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1792+k) && rowsCover profile5843540N7679 (1792+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_15 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (1920+k) && rowsCover profile5843540N7679 (1920+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_16 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2048+k) && rowsCover profile5843540N7679 (2048+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_17 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2176+k) && rowsCover profile5843540N7679 (2176+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_18 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2304+k) && rowsCover profile5843540N7679 (2304+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_19 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2432+k) && rowsCover profile5843540N7679 (2432+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_20 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2560+k) && rowsCover profile5843540N7679 (2560+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_21 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2688+k) && rowsCover profile5843540N7679 (2688+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_22 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2816+k) && rowsCover profile5843540N7679 (2816+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_23 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (2944+k) && rowsCover profile5843540N7679 (2944+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_24 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3072+k) && rowsCover profile5843540N7679 (3072+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_25 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3200+k) && rowsCover profile5843540N7679 (3200+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_26 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3328+k) && rowsCover profile5843540N7679 (3328+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_27 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3456+k) && rowsCover profile5843540N7679 (3456+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_28 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3584+k) && rowsCover profile5843540N7679 (3584+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_29 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3712+k) && rowsCover profile5843540N7679 (3712+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_30 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3840+k) && rowsCover profile5843540N7679 (3840+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_31 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (3968+k) && rowsCover profile5843540N7679 (3968+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_32 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4096+k) && rowsCover profile5843540N7679 (4096+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_33 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4224+k) && rowsCover profile5843540N7679 (4224+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_34 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4352+k) && rowsCover profile5843540N7679 (4352+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_35 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4480+k) && rowsCover profile5843540N7679 (4480+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_36 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4608+k) && rowsCover profile5843540N7679 (4608+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_37 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4736+k) && rowsCover profile5843540N7679 (4736+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_38 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4864+k) && rowsCover profile5843540N7679 (4864+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_39 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (4992+k) && rowsCover profile5843540N7679 (4992+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_40 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (5120+k) && rowsCover profile5843540N7679 (5120+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_41 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (5248+k) && rowsCover profile5843540N7679 (5248+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_42 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (5376+k) && rowsCover profile5843540N7679 (5376+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_43 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (5504+k) && rowsCover profile5843540N7679 (5504+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_44 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (5632+k) && rowsCover profile5843540N7679 (5632+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_45 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (5760+k) && rowsCover profile5843540N7679 (5760+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_46 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (5888+k) && rowsCover profile5843540N7679 (5888+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_47 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6016+k) && rowsCover profile5843540N7679 (6016+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_48 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6144+k) && rowsCover profile5843540N7679 (6144+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_49 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6272+k) && rowsCover profile5843540N7679 (6272+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_50 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6400+k) && rowsCover profile5843540N7679 (6400+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_51 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6528+k) && rowsCover profile5843540N7679 (6528+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_52 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6656+k) && rowsCover profile5843540N7679 (6656+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_53 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6784+k) && rowsCover profile5843540N7679 (6784+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_54 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (6912+k) && rowsCover profile5843540N7679 (6912+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_55 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7040+k) && rowsCover profile5843540N7679 (7040+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_56 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7168+k) && rowsCover profile5843540N7679 (7168+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_57 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7296+k) && rowsCover profile5843540N7679 (7296+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_58 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7424+k) && rowsCover profile5843540N7679 (7424+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_59 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7552+k) && rowsCover profile5843540N7679 (7552+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_60 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7680+k) && rowsCover profile5843540N7679 (7680+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_61 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7808+k) && rowsCover profile5843540N7679 (7808+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_62 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (7936+k) && rowsCover profile5843540N7679 (7936+k)) = true := by decide +kernel

private theorem profile5843540N7679_block_63 : (List.range 128).all (fun k =>
    lowMaskOK profile5843540N7679 (8064+k) && rowsCover profile5843540N7679 (8064+k)) = true := by decide +kernel

private theorem profile5843540N7679_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK profile5843540N7679 m = true ∧ rowsCover profile5843540N7679 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK profile5843540N7679 (128*i+j) &&
        rowsCover profile5843540N7679 (128*i+j)) = true := by
    interval_cases i
    · exact profile5843540N7679_block_0
    · exact profile5843540N7679_block_1
    · exact profile5843540N7679_block_2
    · exact profile5843540N7679_block_3
    · exact profile5843540N7679_block_4
    · exact profile5843540N7679_block_5
    · exact profile5843540N7679_block_6
    · exact profile5843540N7679_block_7
    · exact profile5843540N7679_block_8
    · exact profile5843540N7679_block_9
    · exact profile5843540N7679_block_10
    · exact profile5843540N7679_block_11
    · exact profile5843540N7679_block_12
    · exact profile5843540N7679_block_13
    · exact profile5843540N7679_block_14
    · exact profile5843540N7679_block_15
    · exact profile5843540N7679_block_16
    · exact profile5843540N7679_block_17
    · exact profile5843540N7679_block_18
    · exact profile5843540N7679_block_19
    · exact profile5843540N7679_block_20
    · exact profile5843540N7679_block_21
    · exact profile5843540N7679_block_22
    · exact profile5843540N7679_block_23
    · exact profile5843540N7679_block_24
    · exact profile5843540N7679_block_25
    · exact profile5843540N7679_block_26
    · exact profile5843540N7679_block_27
    · exact profile5843540N7679_block_28
    · exact profile5843540N7679_block_29
    · exact profile5843540N7679_block_30
    · exact profile5843540N7679_block_31
    · exact profile5843540N7679_block_32
    · exact profile5843540N7679_block_33
    · exact profile5843540N7679_block_34
    · exact profile5843540N7679_block_35
    · exact profile5843540N7679_block_36
    · exact profile5843540N7679_block_37
    · exact profile5843540N7679_block_38
    · exact profile5843540N7679_block_39
    · exact profile5843540N7679_block_40
    · exact profile5843540N7679_block_41
    · exact profile5843540N7679_block_42
    · exact profile5843540N7679_block_43
    · exact profile5843540N7679_block_44
    · exact profile5843540N7679_block_45
    · exact profile5843540N7679_block_46
    · exact profile5843540N7679_block_47
    · exact profile5843540N7679_block_48
    · exact profile5843540N7679_block_49
    · exact profile5843540N7679_block_50
    · exact profile5843540N7679_block_51
    · exact profile5843540N7679_block_52
    · exact profile5843540N7679_block_53
    · exact profile5843540N7679_block_54
    · exact profile5843540N7679_block_55
    · exact profile5843540N7679_block_56
    · exact profile5843540N7679_block_57
    · exact profile5843540N7679_block_58
    · exact profile5843540N7679_block_59
    · exact profile5843540N7679_block_60
    · exact profile5843540N7679_block_61
    · exact profile5843540N7679_block_62
    · exact profile5843540N7679_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

theorem profile5843540N7679_checked : CheckedProfile profile5843540N7679 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,fun _ hs => profile5843540N7679_all_masks hs,by decide +kernel⟩
  have h : ∀ i : Fin 13, ((profile5843540N7679.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms profile5843540N7679_checked
end Erdos151.Order67.RankElevenLowWord
