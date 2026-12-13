import Order67ThirteenHighElevenCheckedProfile
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankElevenLowWord
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile5864224N8191 : Certificate := {
  graph := #[6144, 1280, 1280, 4224, 2112, 192, 48, 40, 6, 7168, 518, 529, 521]
  nines := 8191
  base := #[2, 3, 2, 3, 3, 3, 3, 3, 6, 0, 3, 3, 3]
  credits := #[75, 64, 69, 70, 70, 70, 70, 70, 43, 25, 31, 37, 37]
  probes := #[
    [⟨6342,11,15,[(3,15),(4,15),(5,15),(8,15),(9,15),(10,15)]⟩],
    [⟨1337,11,14,[(2,14),(6,14),(7,14),(9,6),(11,14),(12,14)]⟩],
    [⟨1337,11,15,[(1,15),(6,15),(7,15),(9,6),(11,15),(12,15)]⟩],
    [⟨6342,11,14,[(0,14),(4,14),(5,14),(8,14),(9,14),(10,14)]⟩],
    [⟨6342,11,14,[(0,14),(3,14),(5,14),(8,14),(9,14),(10,14)]⟩],
    [⟨6342,11,14,[(0,14),(3,14),(4,14),(8,14),(9,14),(10,14)]⟩],
    [⟨63,11,14,[(7,14),(8,14),(10,14),(11,14),(12,14)]⟩,⟨1337,11,14,[(1,14),(2,14),(7,14),(11,14),(12,14)]⟩],
    [⟨63,11,14,[(6,14),(8,14),(10,14),(11,14),(12,14)]⟩,⟨1337,11,14,[(1,14),(2,14),(6,14),(11,14),(12,14)]⟩],
    [⟨63,11,11,[(6,11),(7,11),(9,6),(10,11),(11,11),(12,11)]⟩,⟨6342,11,11,[(0,11),(3,11),(4,11),(5,11),(9,6),(10,11)]⟩],
    [⟨6342,11,17,[(0,11),(3,11),(4,3),(5,3),(8,11)]⟩,⟨7360,10,8,[(0,3),(1,3),(2,3),(3,3),(4,3),(5,3),(8,3)]⟩,⟨7456,10,17,[(0,17),(1,17),(2,17),(3,3),(4,3),(6,17),(7,17)]⟩,⟨7488,10,17,[(0,17),(1,17),(2,17),(3,3),(4,17),(5,3),(7,17)]⟩,⟨7552,10,17,[(0,17),(1,17),(2,17),(3,17),(4,3),(5,3),(6,17)]⟩,⟨7616,11,17,[(0,11),(1,11),(2,11),(3,11),(4,3),(5,3)]⟩],
    [⟨63,11,14,[(6,4),(7,6),(8,9),(11,9),(12,9)]⟩,⟨527,10,7,[(8,4),(11,4),(12,4)]⟩,⟨535,10,7,[(8,6),(11,6),(12,4)]⟩,⟨542,10,10,[(0,4),(6,2),(7,2),(8,6),(11,6),(12,6)]⟩,⟨551,10,9,[(3,2),(7,2),(8,4),(11,4),(12,4)]⟩,⟨558,10,9,[(0,1),(4,1),(6,1),(7,5),(8,5),(11,4),(12,5)]⟩,⟨566,10,9,[(6,5),(8,5),(11,5),(12,3)]⟩,⟨574,11,9,[(6,3),(7,3),(8,5),(11,3),(12,3)]⟩,⟨575,11,12,[(6,6),(7,6),(8,6),(11,6),(12,6)]⟩,⟨583,10,10,[(4,1),(5,3),(7,2),(8,6),(11,6),(12,6)]⟩,⟨590,10,12,[(4,3),(5,3),(7,3),(8,6),(11,6),(12,6)]⟩,⟨647,10,9,[(3,3),(4,1),(5,1),(8,4),(11,4),(12,4)]⟩,⟨662,10,11,[(0,2),(3,3),(5,1),(6,2),(8,6),(11,6),(12,6)]⟩,⟨710,10,12,[(3,3),(4,3),(5,6),(8,6),(11,6),(12,6)]⟩,⟨711,11,9,[(5,3),(8,6),(11,5),(12,4)]⟩,⟨6342,11,14,[(0,2),(3,4),(4,5),(5,4),(8,9)]⟩],
    [⟨63,11,14,[(6,4),(7,3),(8,6),(10,8),(12,8)]⟩,⟨535,10,9,[(6,1),(8,6),(10,7),(12,7)]⟩,⟨539,10,10,[(5,1),(6,1),(7,4),(8,3),(10,6),(12,9)]⟩,⟨541,10,10,[(1,2),(6,3),(8,5),(10,7),(12,7)]⟩,⟨563,10,11,[(2,2),(3,1),(6,6),(7,1),(8,5),(10,6),(12,6)]⟩,⟨565,10,12,[(1,2),(3,1),(6,6),(7,1),(8,5),(10,6),(12,6)]⟩,⟨569,10,9,[(1,1),(6,5),(7,5),(8,1),(10,4),(12,8)]⟩,⟨575,11,14,[(6,8),(7,8),(8,8),(10,8),(12,8)]⟩,⟨659,10,13,[(2,2),(3,3),(5,3),(6,3),(8,4),(10,7),(12,7)]⟩,⟨661,10,13,[(1,2),(3,3),(5,3),(6,3),(8,4),(10,7),(12,7)]⟩,⟨793,10,11,[(1,3),(2,2),(7,4),(10,7),(12,9)]⟩,⟨817,10,13,[(1,3),(2,2),(3,1),(6,7),(7,1),(10,7),(12,7)]⟩,⟨913,10,14,[(1,3),(2,2),(3,3),(5,3),(6,3),(10,8),(12,8)]⟩,⟨1337,11,14,[(1,3),(2,2),(6,4),(7,3),(12,8)]⟩],
    [⟨63,11,14,[(6,3),(7,3),(8,6),(10,8),(11,8)]⟩,⟨527,10,8,[(8,6),(10,8),(11,8)]⟩,⟨539,10,10,[(5,1),(6,3),(7,1),(8,3),(10,6),(11,6)]⟩,⟨541,10,11,[(5,3),(6,3),(7,3),(8,2),(10,6),(11,8)]⟩,⟨555,10,11,[(4,2),(6,2),(7,5),(8,3),(10,5),(11,5)]⟩,⟨557,10,12,[(1,1),(4,3),(6,3),(7,6),(8,4),(10,6),(11,6)]⟩,⟨569,10,9,[(1,1),(6,4),(7,5),(8,1),(10,4),(11,8)]⟩,⟨575,11,14,[(6,8),(7,8),(8,8),(10,8),(11,8)]⟩,⟨587,10,11,[(4,3),(5,2),(7,2),(8,3),(10,6),(11,6)]⟩,⟨589,10,13,[(1,3),(4,2),(5,2),(7,2),(8,6),(10,8),(11,8)]⟩,⟨793,10,13,[(1,3),(2,2),(5,2),(6,2),(7,6),(10,7),(11,8)]⟩,⟨809,10,13,[(1,3),(2,2),(4,2),(6,2),(7,7),(10,7),(11,7)]⟩,⟨841,10,14,[(1,3),(2,2),(4,3),(5,3),(7,3),(10,8),(11,8)]⟩,⟨1337,11,14,[(1,6),(2,2),(6,3),(7,3),(11,8)]⟩]]
  cap := 18
}

private theorem profile5864224N8191_block_0 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (0+k) && rowsCover profile5864224N8191 (0+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_1 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (128+k) && rowsCover profile5864224N8191 (128+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_2 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (256+k) && rowsCover profile5864224N8191 (256+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_3 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (384+k) && rowsCover profile5864224N8191 (384+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_4 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (512+k) && rowsCover profile5864224N8191 (512+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_5 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (640+k) && rowsCover profile5864224N8191 (640+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_6 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (768+k) && rowsCover profile5864224N8191 (768+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_7 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (896+k) && rowsCover profile5864224N8191 (896+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_8 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1024+k) && rowsCover profile5864224N8191 (1024+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_9 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1152+k) && rowsCover profile5864224N8191 (1152+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_10 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1280+k) && rowsCover profile5864224N8191 (1280+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_11 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1408+k) && rowsCover profile5864224N8191 (1408+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_12 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1536+k) && rowsCover profile5864224N8191 (1536+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_13 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1664+k) && rowsCover profile5864224N8191 (1664+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_14 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1792+k) && rowsCover profile5864224N8191 (1792+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_15 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (1920+k) && rowsCover profile5864224N8191 (1920+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_16 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2048+k) && rowsCover profile5864224N8191 (2048+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_17 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2176+k) && rowsCover profile5864224N8191 (2176+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_18 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2304+k) && rowsCover profile5864224N8191 (2304+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_19 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2432+k) && rowsCover profile5864224N8191 (2432+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_20 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2560+k) && rowsCover profile5864224N8191 (2560+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_21 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2688+k) && rowsCover profile5864224N8191 (2688+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_22 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2816+k) && rowsCover profile5864224N8191 (2816+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_23 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (2944+k) && rowsCover profile5864224N8191 (2944+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_24 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3072+k) && rowsCover profile5864224N8191 (3072+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_25 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3200+k) && rowsCover profile5864224N8191 (3200+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_26 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3328+k) && rowsCover profile5864224N8191 (3328+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_27 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3456+k) && rowsCover profile5864224N8191 (3456+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_28 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3584+k) && rowsCover profile5864224N8191 (3584+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_29 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3712+k) && rowsCover profile5864224N8191 (3712+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_30 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3840+k) && rowsCover profile5864224N8191 (3840+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_31 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (3968+k) && rowsCover profile5864224N8191 (3968+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_32 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4096+k) && rowsCover profile5864224N8191 (4096+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_33 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4224+k) && rowsCover profile5864224N8191 (4224+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_34 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4352+k) && rowsCover profile5864224N8191 (4352+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_35 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4480+k) && rowsCover profile5864224N8191 (4480+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_36 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4608+k) && rowsCover profile5864224N8191 (4608+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_37 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4736+k) && rowsCover profile5864224N8191 (4736+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_38 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4864+k) && rowsCover profile5864224N8191 (4864+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_39 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (4992+k) && rowsCover profile5864224N8191 (4992+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_40 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (5120+k) && rowsCover profile5864224N8191 (5120+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_41 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (5248+k) && rowsCover profile5864224N8191 (5248+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_42 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (5376+k) && rowsCover profile5864224N8191 (5376+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_43 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (5504+k) && rowsCover profile5864224N8191 (5504+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_44 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (5632+k) && rowsCover profile5864224N8191 (5632+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_45 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (5760+k) && rowsCover profile5864224N8191 (5760+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_46 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (5888+k) && rowsCover profile5864224N8191 (5888+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_47 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6016+k) && rowsCover profile5864224N8191 (6016+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_48 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6144+k) && rowsCover profile5864224N8191 (6144+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_49 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6272+k) && rowsCover profile5864224N8191 (6272+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_50 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6400+k) && rowsCover profile5864224N8191 (6400+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_51 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6528+k) && rowsCover profile5864224N8191 (6528+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_52 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6656+k) && rowsCover profile5864224N8191 (6656+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_53 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6784+k) && rowsCover profile5864224N8191 (6784+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_54 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (6912+k) && rowsCover profile5864224N8191 (6912+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_55 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7040+k) && rowsCover profile5864224N8191 (7040+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_56 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7168+k) && rowsCover profile5864224N8191 (7168+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_57 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7296+k) && rowsCover profile5864224N8191 (7296+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_58 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7424+k) && rowsCover profile5864224N8191 (7424+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_59 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7552+k) && rowsCover profile5864224N8191 (7552+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_60 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7680+k) && rowsCover profile5864224N8191 (7680+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_61 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7808+k) && rowsCover profile5864224N8191 (7808+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_62 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (7936+k) && rowsCover profile5864224N8191 (7936+k)) = true := by decide +kernel

private theorem profile5864224N8191_block_63 : (List.range 128).all (fun k =>
    lowMaskOK profile5864224N8191 (8064+k) && rowsCover profile5864224N8191 (8064+k)) = true := by decide +kernel

private theorem profile5864224N8191_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK profile5864224N8191 m = true ∧ rowsCover profile5864224N8191 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK profile5864224N8191 (128*i+j) &&
        rowsCover profile5864224N8191 (128*i+j)) = true := by
    interval_cases i
    · exact profile5864224N8191_block_0
    · exact profile5864224N8191_block_1
    · exact profile5864224N8191_block_2
    · exact profile5864224N8191_block_3
    · exact profile5864224N8191_block_4
    · exact profile5864224N8191_block_5
    · exact profile5864224N8191_block_6
    · exact profile5864224N8191_block_7
    · exact profile5864224N8191_block_8
    · exact profile5864224N8191_block_9
    · exact profile5864224N8191_block_10
    · exact profile5864224N8191_block_11
    · exact profile5864224N8191_block_12
    · exact profile5864224N8191_block_13
    · exact profile5864224N8191_block_14
    · exact profile5864224N8191_block_15
    · exact profile5864224N8191_block_16
    · exact profile5864224N8191_block_17
    · exact profile5864224N8191_block_18
    · exact profile5864224N8191_block_19
    · exact profile5864224N8191_block_20
    · exact profile5864224N8191_block_21
    · exact profile5864224N8191_block_22
    · exact profile5864224N8191_block_23
    · exact profile5864224N8191_block_24
    · exact profile5864224N8191_block_25
    · exact profile5864224N8191_block_26
    · exact profile5864224N8191_block_27
    · exact profile5864224N8191_block_28
    · exact profile5864224N8191_block_29
    · exact profile5864224N8191_block_30
    · exact profile5864224N8191_block_31
    · exact profile5864224N8191_block_32
    · exact profile5864224N8191_block_33
    · exact profile5864224N8191_block_34
    · exact profile5864224N8191_block_35
    · exact profile5864224N8191_block_36
    · exact profile5864224N8191_block_37
    · exact profile5864224N8191_block_38
    · exact profile5864224N8191_block_39
    · exact profile5864224N8191_block_40
    · exact profile5864224N8191_block_41
    · exact profile5864224N8191_block_42
    · exact profile5864224N8191_block_43
    · exact profile5864224N8191_block_44
    · exact profile5864224N8191_block_45
    · exact profile5864224N8191_block_46
    · exact profile5864224N8191_block_47
    · exact profile5864224N8191_block_48
    · exact profile5864224N8191_block_49
    · exact profile5864224N8191_block_50
    · exact profile5864224N8191_block_51
    · exact profile5864224N8191_block_52
    · exact profile5864224N8191_block_53
    · exact profile5864224N8191_block_54
    · exact profile5864224N8191_block_55
    · exact profile5864224N8191_block_56
    · exact profile5864224N8191_block_57
    · exact profile5864224N8191_block_58
    · exact profile5864224N8191_block_59
    · exact profile5864224N8191_block_60
    · exact profile5864224N8191_block_61
    · exact profile5864224N8191_block_62
    · exact profile5864224N8191_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

theorem profile5864224N8191_checked : CheckedProfile profile5864224N8191 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,fun _ hs => profile5864224N8191_all_masks hs,by decide +kernel⟩
  have h : ∀ i : Fin 13, ((profile5864224N8191.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms profile5864224N8191_checked
end Erdos151.Order67.RankElevenLowWord
