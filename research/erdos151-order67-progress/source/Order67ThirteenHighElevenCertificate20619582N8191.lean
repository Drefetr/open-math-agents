import Order67ThirteenHighElevenCheckedProfile
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankElevenLowWord
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile20619582N8191 : Certificate := {
  graph := #[3072, 3072, 640, 384, 576, 320, 48, 12, 4136, 4116, 4099, 4099, 3840]
  nines := 8191
  base := #[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 5]
  credits := #[50, 50, 45, 45, 45, 45, 30, 30, 24, 25, 25, 25, 0]
  probes := #[
    [⟨3132,11,10,[(1,10),(6,10),(7,10),(8,10),(9,10),(12,10)]⟩],
    [⟨3132,11,10,[(0,10),(6,10),(7,10),(8,10),(9,10),(12,10)]⟩],
    [⟨963,11,9,[(3,9),(4,9),(5,9),(10,9),(11,9),(12,9)]⟩],
    [⟨963,11,9,[(2,9),(4,9),(5,9),(10,9),(11,9),(12,9)]⟩],
    [⟨963,11,9,[(2,9),(3,9),(5,9),(10,9),(11,9),(12,9)]⟩],
    [⟨963,11,9,[(2,9),(3,9),(4,9),(10,9),(11,9),(12,9)]⟩],
    [⟨63,11,8,[(7,8),(8,8),(9,8),(10,8),(11,8),(12,5)]⟩,⟨3132,11,8,[(0,8),(1,8),(7,8),(8,8),(9,8),(12,5)]⟩],
    [⟨63,11,8,[(6,8),(8,8),(9,8),(10,8),(11,8),(12,5)]⟩,⟨3132,11,8,[(0,8),(1,8),(6,8),(8,8),(9,8),(12,5)]⟩],
    [⟨63,11,8,[(6,5),(7,2),(9,6),(10,6),(11,6)]⟩,⟨3132,11,8,[(0,5),(6,5),(7,2),(9,6)]⟩,⟨4141,10,7,[(6,1),(7,5),(9,5),(10,5),(11,5)]⟩,⟨4142,10,6,[(6,1),(7,5),(9,5),(10,5),(11,5)]⟩,⟨4153,10,7,[(6,5),(7,1),(9,5),(10,5),(11,5)]⟩,⟨4154,10,7,[(6,5),(7,1),(9,5),(10,5),(11,5)]⟩,⟨4156,10,8,[(6,7),(7,7),(9,7),(10,6),(11,6)]⟩,⟨4159,11,8,[(6,6),(7,6),(9,6),(10,6),(11,6)]⟩],
    [⟨63,11,8,[(6,4),(7,3),(8,6),(10,6),(11,6)]⟩,⟨3132,11,8,[(0,5),(6,4),(7,3),(8,6)]⟩,⟨4125,10,6,[(6,1),(7,4),(8,4),(10,4),(11,4)]⟩,⟨4126,10,6,[(6,1),(7,4),(8,4),(10,4),(11,4)]⟩,⟨4149,10,6,[(6,4),(7,1),(8,4),(10,4),(11,4)]⟩,⟨4150,10,6,[(6,4),(7,1),(8,4),(10,4),(11,4)]⟩,⟨4156,10,8,[(6,7),(7,7),(8,7),(10,6),(11,6)]⟩,⟨4159,11,8,[(6,6),(7,6),(8,6),(10,6),(11,6)]⟩],
    [⟨63,11,8,[(6,3),(7,3),(8,4),(9,4),(11,5)]⟩,⟨963,11,8,[(2,3),(3,3),(4,3),(5,3),(11,5)]⟩,⟨4111,10,5,[(7,3),(8,3),(9,3),(11,5)]⟩,⟨4123,10,6,[(5,1),(6,2),(7,1),(8,4),(9,4),(11,6)]⟩,⟨4135,10,6,[(3,1),(7,2),(8,4),(9,4),(11,6)]⟩,⟨4147,10,5,[(6,2),(8,3),(9,3),(11,5)]⟩,⟨4159,11,8,[(6,5),(7,5),(8,5),(9,5),(11,5)]⟩,⟨4167,10,8,[(3,1),(4,2),(5,1),(7,2),(8,4),(9,4),(11,7)]⟩,⟨4171,10,7,[(4,1),(5,1),(7,2),(8,4),(9,3),(11,7)]⟩,⟨4243,10,6,[(2,1),(3,1),(6,1),(8,2),(9,4),(11,6)]⟩,⟨4259,10,8,[(2,1),(3,1),(4,1),(6,2),(8,4),(9,4),(11,7)]⟩,⟨4291,10,8,[(2,1),(3,1),(4,1),(5,1),(8,4),(9,4),(11,7)]⟩],
    [⟨63,11,8,[(6,3),(7,3),(8,4),(9,4),(10,5)]⟩,⟨963,11,8,[(2,3),(3,3),(4,3),(5,3),(10,5)]⟩,⟨4111,10,5,[(7,3),(8,3),(9,4),(10,5)]⟩,⟨4123,10,6,[(5,1),(6,1),(7,1),(8,5),(9,4),(10,6)]⟩,⟨4135,10,6,[(3,1),(7,2),(8,4),(9,5),(10,6)]⟩,⟨4147,10,5,[(6,3),(8,3),(9,3),(10,5)]⟩,⟨4159,11,8,[(6,5),(7,5),(8,5),(9,5),(10,5)]⟩,⟨4167,10,7,[(3,1),(4,2),(5,1),(7,2),(8,3),(9,4),(10,7)]⟩,⟨4171,10,7,[(4,1),(5,1),(7,1),(8,4),(9,3),(10,7)]⟩,⟨4243,10,7,[(2,3),(3,1),(5,1),(6,1),(8,3),(9,5),(10,7)]⟩,⟨4259,10,7,[(2,1),(3,1),(4,1),(6,1),(8,5),(9,5),(10,7)]⟩,⟨4291,10,8,[(2,1),(3,1),(4,1),(5,1),(8,4),(9,4),(10,7)]⟩],
    [⟨963,11,5,[(2,5),(3,5),(4,5),(5,5)]⟩,⟨1984,10,0,[]⟩,⟨3008,10,0,[]⟩,⟨3132,11,5,[(0,5),(1,5),(6,5),(7,5)]⟩,⟨3348,10,0,[]⟩,⟨3396,10,0,[]⟩,⟨3472,10,0,[]⟩,⟨3520,10,0,[]⟩,⟨3624,10,0,[]⟩,⟨3656,10,0,[]⟩,⟨3744,10,0,[]⟩,⟨3776,10,0,[]⟩,⟨3840,9,0,[]⟩,⟨3904,10,0,[]⟩,⟨3968,10,0,[]⟩,⟨4032,10,0,[]⟩,⟨4032,11,5,[(0,5),(1,5),(2,5),(3,5),(4,5),(5,5)]⟩]]
  cap := 10
}

private theorem profile20619582N8191_block_0 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (0+k) && rowsCover profile20619582N8191 (0+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_1 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (128+k) && rowsCover profile20619582N8191 (128+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_2 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (256+k) && rowsCover profile20619582N8191 (256+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_3 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (384+k) && rowsCover profile20619582N8191 (384+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_4 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (512+k) && rowsCover profile20619582N8191 (512+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_5 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (640+k) && rowsCover profile20619582N8191 (640+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_6 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (768+k) && rowsCover profile20619582N8191 (768+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_7 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (896+k) && rowsCover profile20619582N8191 (896+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_8 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1024+k) && rowsCover profile20619582N8191 (1024+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_9 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1152+k) && rowsCover profile20619582N8191 (1152+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_10 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1280+k) && rowsCover profile20619582N8191 (1280+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_11 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1408+k) && rowsCover profile20619582N8191 (1408+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_12 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1536+k) && rowsCover profile20619582N8191 (1536+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_13 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1664+k) && rowsCover profile20619582N8191 (1664+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_14 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1792+k) && rowsCover profile20619582N8191 (1792+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_15 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (1920+k) && rowsCover profile20619582N8191 (1920+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_16 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2048+k) && rowsCover profile20619582N8191 (2048+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_17 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2176+k) && rowsCover profile20619582N8191 (2176+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_18 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2304+k) && rowsCover profile20619582N8191 (2304+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_19 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2432+k) && rowsCover profile20619582N8191 (2432+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_20 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2560+k) && rowsCover profile20619582N8191 (2560+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_21 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2688+k) && rowsCover profile20619582N8191 (2688+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_22 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2816+k) && rowsCover profile20619582N8191 (2816+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_23 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (2944+k) && rowsCover profile20619582N8191 (2944+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_24 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3072+k) && rowsCover profile20619582N8191 (3072+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_25 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3200+k) && rowsCover profile20619582N8191 (3200+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_26 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3328+k) && rowsCover profile20619582N8191 (3328+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_27 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3456+k) && rowsCover profile20619582N8191 (3456+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_28 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3584+k) && rowsCover profile20619582N8191 (3584+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_29 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3712+k) && rowsCover profile20619582N8191 (3712+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_30 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3840+k) && rowsCover profile20619582N8191 (3840+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_31 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (3968+k) && rowsCover profile20619582N8191 (3968+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_32 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4096+k) && rowsCover profile20619582N8191 (4096+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_33 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4224+k) && rowsCover profile20619582N8191 (4224+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_34 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4352+k) && rowsCover profile20619582N8191 (4352+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_35 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4480+k) && rowsCover profile20619582N8191 (4480+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_36 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4608+k) && rowsCover profile20619582N8191 (4608+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_37 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4736+k) && rowsCover profile20619582N8191 (4736+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_38 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4864+k) && rowsCover profile20619582N8191 (4864+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_39 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (4992+k) && rowsCover profile20619582N8191 (4992+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_40 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (5120+k) && rowsCover profile20619582N8191 (5120+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_41 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (5248+k) && rowsCover profile20619582N8191 (5248+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_42 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (5376+k) && rowsCover profile20619582N8191 (5376+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_43 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (5504+k) && rowsCover profile20619582N8191 (5504+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_44 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (5632+k) && rowsCover profile20619582N8191 (5632+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_45 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (5760+k) && rowsCover profile20619582N8191 (5760+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_46 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (5888+k) && rowsCover profile20619582N8191 (5888+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_47 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6016+k) && rowsCover profile20619582N8191 (6016+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_48 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6144+k) && rowsCover profile20619582N8191 (6144+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_49 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6272+k) && rowsCover profile20619582N8191 (6272+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_50 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6400+k) && rowsCover profile20619582N8191 (6400+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_51 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6528+k) && rowsCover profile20619582N8191 (6528+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_52 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6656+k) && rowsCover profile20619582N8191 (6656+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_53 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6784+k) && rowsCover profile20619582N8191 (6784+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_54 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (6912+k) && rowsCover profile20619582N8191 (6912+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_55 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7040+k) && rowsCover profile20619582N8191 (7040+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_56 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7168+k) && rowsCover profile20619582N8191 (7168+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_57 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7296+k) && rowsCover profile20619582N8191 (7296+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_58 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7424+k) && rowsCover profile20619582N8191 (7424+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_59 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7552+k) && rowsCover profile20619582N8191 (7552+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_60 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7680+k) && rowsCover profile20619582N8191 (7680+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_61 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7808+k) && rowsCover profile20619582N8191 (7808+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_62 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (7936+k) && rowsCover profile20619582N8191 (7936+k)) = true := by decide +kernel

private theorem profile20619582N8191_block_63 : (List.range 128).all (fun k =>
    lowMaskOK profile20619582N8191 (8064+k) && rowsCover profile20619582N8191 (8064+k)) = true := by decide +kernel

private theorem profile20619582N8191_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK profile20619582N8191 m = true ∧ rowsCover profile20619582N8191 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK profile20619582N8191 (128*i+j) &&
        rowsCover profile20619582N8191 (128*i+j)) = true := by
    interval_cases i
    · exact profile20619582N8191_block_0
    · exact profile20619582N8191_block_1
    · exact profile20619582N8191_block_2
    · exact profile20619582N8191_block_3
    · exact profile20619582N8191_block_4
    · exact profile20619582N8191_block_5
    · exact profile20619582N8191_block_6
    · exact profile20619582N8191_block_7
    · exact profile20619582N8191_block_8
    · exact profile20619582N8191_block_9
    · exact profile20619582N8191_block_10
    · exact profile20619582N8191_block_11
    · exact profile20619582N8191_block_12
    · exact profile20619582N8191_block_13
    · exact profile20619582N8191_block_14
    · exact profile20619582N8191_block_15
    · exact profile20619582N8191_block_16
    · exact profile20619582N8191_block_17
    · exact profile20619582N8191_block_18
    · exact profile20619582N8191_block_19
    · exact profile20619582N8191_block_20
    · exact profile20619582N8191_block_21
    · exact profile20619582N8191_block_22
    · exact profile20619582N8191_block_23
    · exact profile20619582N8191_block_24
    · exact profile20619582N8191_block_25
    · exact profile20619582N8191_block_26
    · exact profile20619582N8191_block_27
    · exact profile20619582N8191_block_28
    · exact profile20619582N8191_block_29
    · exact profile20619582N8191_block_30
    · exact profile20619582N8191_block_31
    · exact profile20619582N8191_block_32
    · exact profile20619582N8191_block_33
    · exact profile20619582N8191_block_34
    · exact profile20619582N8191_block_35
    · exact profile20619582N8191_block_36
    · exact profile20619582N8191_block_37
    · exact profile20619582N8191_block_38
    · exact profile20619582N8191_block_39
    · exact profile20619582N8191_block_40
    · exact profile20619582N8191_block_41
    · exact profile20619582N8191_block_42
    · exact profile20619582N8191_block_43
    · exact profile20619582N8191_block_44
    · exact profile20619582N8191_block_45
    · exact profile20619582N8191_block_46
    · exact profile20619582N8191_block_47
    · exact profile20619582N8191_block_48
    · exact profile20619582N8191_block_49
    · exact profile20619582N8191_block_50
    · exact profile20619582N8191_block_51
    · exact profile20619582N8191_block_52
    · exact profile20619582N8191_block_53
    · exact profile20619582N8191_block_54
    · exact profile20619582N8191_block_55
    · exact profile20619582N8191_block_56
    · exact profile20619582N8191_block_57
    · exact profile20619582N8191_block_58
    · exact profile20619582N8191_block_59
    · exact profile20619582N8191_block_60
    · exact profile20619582N8191_block_61
    · exact profile20619582N8191_block_62
    · exact profile20619582N8191_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

theorem profile20619582N8191_checked : CheckedProfile profile20619582N8191 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,fun _ hs => profile20619582N8191_all_masks hs,by decide +kernel⟩
  have h : ∀ i : Fin 13, ((profile20619582N8191.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms profile20619582N8191_checked
end Erdos151.Order67.RankElevenLowWord
