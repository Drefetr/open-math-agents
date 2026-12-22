import Order67ThirteenHighElevenCheckedProfile
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankElevenLowWord
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile20619581N4095 : Certificate := {
  graph := #[3072, 3072, 640, 640, 320, 320, 48, 12, 4144, 4108, 4099, 4099, 3840]
  nines := 4095
  base := #[0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0]
  credits := #[20, 20, 15, 15, 15, 15, 10, 10, 16, 16, 16, 16, 0]
  probes := #[
    [⟨3132,11,4,[(1,4),(6,4),(7,4),(8,4),(9,4),(12,4)]⟩],
    [⟨3132,11,4,[(0,4),(6,4),(7,4),(8,4),(9,4),(12,4)]⟩],
    [⟨691,11,3,[(3,3),(6,3),(8,3),(10,3),(11,3)]⟩,⟨963,11,3,[(3,3),(4,3),(5,3),(10,3),(11,3)]⟩],
    [⟨691,11,3,[(2,3),(6,3),(8,3),(10,3),(11,3)]⟩,⟨963,11,3,[(2,3),(4,3),(5,3),(10,3),(11,3)]⟩],
    [⟨335,11,3,[(5,3),(7,3),(9,3),(10,3),(11,3)]⟩,⟨963,11,3,[(2,3),(3,3),(5,3),(10,3),(11,3)]⟩],
    [⟨335,11,3,[(4,3),(7,3),(9,3),(10,3),(11,3)]⟩,⟨963,11,3,[(2,3),(3,3),(4,3),(10,3),(11,3)]⟩],
    [⟨63,11,2,[(7,2),(8,2),(9,2),(10,2),(11,2)]⟩,⟨691,11,2,[(2,2),(3,2),(8,2),(10,2),(11,2)]⟩,⟨3132,11,2,[(0,2),(1,2),(7,2),(8,2),(9,2)]⟩],
    [⟨63,11,2,[(6,2),(8,2),(9,2),(10,2),(11,2)]⟩,⟨335,11,2,[(4,2),(5,2),(9,2),(10,2),(11,2)]⟩,⟨3132,11,2,[(0,2),(1,2),(6,2),(8,2),(9,2)]⟩],
    [⟨63,11,4,[(6,4),(7,2),(9,2),(10,4),(11,4)]⟩,⟨691,11,4,[(2,1),(3,1),(6,4),(10,4),(11,4)]⟩,⟨3132,11,4,[(0,4),(6,4),(7,2),(9,2)]⟩,⟨4149,10,4,[(3,1),(6,4),(7,2),(9,2),(10,4),(11,4)]⟩,⟨4150,10,4,[(3,1),(6,4),(7,2),(9,2),(10,4),(11,4)]⟩,⟨4153,10,4,[(2,1),(6,4),(7,2),(9,2),(10,4),(11,4)]⟩,⟨4154,10,4,[(2,1),(6,4),(7,2),(9,2),(10,4),(11,4)]⟩,⟨4159,11,4,[(6,4),(7,2),(9,2),(10,4),(11,4)]⟩,⟨4273,10,4,[(2,1),(3,1),(6,4),(9,2),(10,4),(11,4)]⟩,⟨4274,10,4,[(2,1),(3,1),(6,4),(9,2),(10,4),(11,4)]⟩],
    [⟨63,11,4,[(6,2),(7,4),(8,2),(10,4),(11,4)]⟩,⟨335,11,4,[(4,1),(5,1),(7,4),(10,4),(11,4)]⟩,⟨3132,11,4,[(0,4),(6,2),(7,4),(8,2)]⟩,⟨4125,10,4,[(5,1),(6,2),(7,4),(8,2),(10,4),(11,4)]⟩,⟨4126,10,4,[(5,1),(6,2),(7,4),(8,2),(10,4),(11,4)]⟩,⟨4141,10,4,[(4,1),(6,2),(7,4),(8,2),(10,4),(11,4)]⟩,⟨4142,10,4,[(4,1),(6,2),(7,4),(8,2),(10,4),(11,4)]⟩,⟨4159,11,4,[(6,2),(7,4),(8,2),(10,4),(11,4)]⟩,⟨4173,10,4,[(4,1),(5,1),(7,4),(8,2),(10,4),(11,4)]⟩,⟨4174,10,4,[(4,1),(5,1),(7,4),(8,2),(10,4),(11,4)]⟩],
    [⟨63,11,4,[(6,4),(7,4),(8,4),(9,4),(11,4)]⟩,⟨335,11,4,[(4,4),(5,4),(7,4),(9,4),(11,4)]⟩,⟨691,11,4,[(2,4),(3,4),(6,4),(8,4),(11,4)]⟩,⟨963,11,4,[(2,4),(3,4),(4,4),(5,4),(11,4)]⟩,⟨4159,11,4,[(6,4),(7,4),(8,4),(9,4),(11,4)]⟩],
    [⟨63,11,4,[(6,4),(7,4),(8,4),(9,4),(10,4)]⟩,⟨335,11,4,[(4,4),(5,4),(7,4),(9,4),(10,4)]⟩,⟨691,11,4,[(2,4),(3,4),(6,4),(8,4),(10,4)]⟩,⟨963,11,4,[(2,4),(3,4),(4,4),(5,4),(10,4)]⟩,⟨4159,11,4,[(6,4),(7,4),(8,4),(9,4),(10,4)]⟩],
    []]
  cap := 4
}

private theorem profile20619581N4095_block_0 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (0+k) && rowsCover profile20619581N4095 (0+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_1 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (128+k) && rowsCover profile20619581N4095 (128+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_2 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (256+k) && rowsCover profile20619581N4095 (256+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_3 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (384+k) && rowsCover profile20619581N4095 (384+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_4 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (512+k) && rowsCover profile20619581N4095 (512+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_5 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (640+k) && rowsCover profile20619581N4095 (640+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_6 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (768+k) && rowsCover profile20619581N4095 (768+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_7 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (896+k) && rowsCover profile20619581N4095 (896+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_8 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1024+k) && rowsCover profile20619581N4095 (1024+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_9 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1152+k) && rowsCover profile20619581N4095 (1152+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_10 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1280+k) && rowsCover profile20619581N4095 (1280+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_11 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1408+k) && rowsCover profile20619581N4095 (1408+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_12 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1536+k) && rowsCover profile20619581N4095 (1536+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_13 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1664+k) && rowsCover profile20619581N4095 (1664+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_14 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1792+k) && rowsCover profile20619581N4095 (1792+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_15 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (1920+k) && rowsCover profile20619581N4095 (1920+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_16 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2048+k) && rowsCover profile20619581N4095 (2048+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_17 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2176+k) && rowsCover profile20619581N4095 (2176+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_18 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2304+k) && rowsCover profile20619581N4095 (2304+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_19 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2432+k) && rowsCover profile20619581N4095 (2432+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_20 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2560+k) && rowsCover profile20619581N4095 (2560+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_21 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2688+k) && rowsCover profile20619581N4095 (2688+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_22 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2816+k) && rowsCover profile20619581N4095 (2816+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_23 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (2944+k) && rowsCover profile20619581N4095 (2944+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_24 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3072+k) && rowsCover profile20619581N4095 (3072+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_25 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3200+k) && rowsCover profile20619581N4095 (3200+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_26 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3328+k) && rowsCover profile20619581N4095 (3328+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_27 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3456+k) && rowsCover profile20619581N4095 (3456+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_28 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3584+k) && rowsCover profile20619581N4095 (3584+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_29 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3712+k) && rowsCover profile20619581N4095 (3712+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_30 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3840+k) && rowsCover profile20619581N4095 (3840+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_31 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (3968+k) && rowsCover profile20619581N4095 (3968+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_32 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4096+k) && rowsCover profile20619581N4095 (4096+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_33 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4224+k) && rowsCover profile20619581N4095 (4224+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_34 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4352+k) && rowsCover profile20619581N4095 (4352+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_35 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4480+k) && rowsCover profile20619581N4095 (4480+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_36 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4608+k) && rowsCover profile20619581N4095 (4608+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_37 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4736+k) && rowsCover profile20619581N4095 (4736+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_38 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4864+k) && rowsCover profile20619581N4095 (4864+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_39 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (4992+k) && rowsCover profile20619581N4095 (4992+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_40 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (5120+k) && rowsCover profile20619581N4095 (5120+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_41 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (5248+k) && rowsCover profile20619581N4095 (5248+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_42 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (5376+k) && rowsCover profile20619581N4095 (5376+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_43 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (5504+k) && rowsCover profile20619581N4095 (5504+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_44 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (5632+k) && rowsCover profile20619581N4095 (5632+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_45 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (5760+k) && rowsCover profile20619581N4095 (5760+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_46 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (5888+k) && rowsCover profile20619581N4095 (5888+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_47 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6016+k) && rowsCover profile20619581N4095 (6016+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_48 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6144+k) && rowsCover profile20619581N4095 (6144+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_49 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6272+k) && rowsCover profile20619581N4095 (6272+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_50 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6400+k) && rowsCover profile20619581N4095 (6400+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_51 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6528+k) && rowsCover profile20619581N4095 (6528+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_52 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6656+k) && rowsCover profile20619581N4095 (6656+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_53 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6784+k) && rowsCover profile20619581N4095 (6784+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_54 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (6912+k) && rowsCover profile20619581N4095 (6912+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_55 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7040+k) && rowsCover profile20619581N4095 (7040+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_56 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7168+k) && rowsCover profile20619581N4095 (7168+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_57 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7296+k) && rowsCover profile20619581N4095 (7296+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_58 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7424+k) && rowsCover profile20619581N4095 (7424+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_59 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7552+k) && rowsCover profile20619581N4095 (7552+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_60 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7680+k) && rowsCover profile20619581N4095 (7680+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_61 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7808+k) && rowsCover profile20619581N4095 (7808+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_62 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (7936+k) && rowsCover profile20619581N4095 (7936+k)) = true := by decide +kernel

private theorem profile20619581N4095_block_63 : (List.range 128).all (fun k =>
    lowMaskOK profile20619581N4095 (8064+k) && rowsCover profile20619581N4095 (8064+k)) = true := by decide +kernel

private theorem profile20619581N4095_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK profile20619581N4095 m = true ∧ rowsCover profile20619581N4095 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK profile20619581N4095 (128*i+j) &&
        rowsCover profile20619581N4095 (128*i+j)) = true := by
    interval_cases i
    · exact profile20619581N4095_block_0
    · exact profile20619581N4095_block_1
    · exact profile20619581N4095_block_2
    · exact profile20619581N4095_block_3
    · exact profile20619581N4095_block_4
    · exact profile20619581N4095_block_5
    · exact profile20619581N4095_block_6
    · exact profile20619581N4095_block_7
    · exact profile20619581N4095_block_8
    · exact profile20619581N4095_block_9
    · exact profile20619581N4095_block_10
    · exact profile20619581N4095_block_11
    · exact profile20619581N4095_block_12
    · exact profile20619581N4095_block_13
    · exact profile20619581N4095_block_14
    · exact profile20619581N4095_block_15
    · exact profile20619581N4095_block_16
    · exact profile20619581N4095_block_17
    · exact profile20619581N4095_block_18
    · exact profile20619581N4095_block_19
    · exact profile20619581N4095_block_20
    · exact profile20619581N4095_block_21
    · exact profile20619581N4095_block_22
    · exact profile20619581N4095_block_23
    · exact profile20619581N4095_block_24
    · exact profile20619581N4095_block_25
    · exact profile20619581N4095_block_26
    · exact profile20619581N4095_block_27
    · exact profile20619581N4095_block_28
    · exact profile20619581N4095_block_29
    · exact profile20619581N4095_block_30
    · exact profile20619581N4095_block_31
    · exact profile20619581N4095_block_32
    · exact profile20619581N4095_block_33
    · exact profile20619581N4095_block_34
    · exact profile20619581N4095_block_35
    · exact profile20619581N4095_block_36
    · exact profile20619581N4095_block_37
    · exact profile20619581N4095_block_38
    · exact profile20619581N4095_block_39
    · exact profile20619581N4095_block_40
    · exact profile20619581N4095_block_41
    · exact profile20619581N4095_block_42
    · exact profile20619581N4095_block_43
    · exact profile20619581N4095_block_44
    · exact profile20619581N4095_block_45
    · exact profile20619581N4095_block_46
    · exact profile20619581N4095_block_47
    · exact profile20619581N4095_block_48
    · exact profile20619581N4095_block_49
    · exact profile20619581N4095_block_50
    · exact profile20619581N4095_block_51
    · exact profile20619581N4095_block_52
    · exact profile20619581N4095_block_53
    · exact profile20619581N4095_block_54
    · exact profile20619581N4095_block_55
    · exact profile20619581N4095_block_56
    · exact profile20619581N4095_block_57
    · exact profile20619581N4095_block_58
    · exact profile20619581N4095_block_59
    · exact profile20619581N4095_block_60
    · exact profile20619581N4095_block_61
    · exact profile20619581N4095_block_62
    · exact profile20619581N4095_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

theorem profile20619581N4095_checked : CheckedProfile profile20619581N4095 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,fun _ hs => profile20619581N4095_all_masks hs,by decide +kernel⟩
  have h : ∀ i : Fin 13, ((profile20619581N4095.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms profile20619581N4095_checked
end Erdos151.Order67.RankElevenLowWord
