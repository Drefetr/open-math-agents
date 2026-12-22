import Order67ThirteenHighElevenCheckedProfile
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankElevenLowWord
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile5843511N7679 : Certificate := {
  graph := #[6144, 6144, 1280, 1280, 192, 192, 48, 48, 12, 7168, 524, 515, 515]
  nines := 7679
  base := #[0, 0, 2, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0]
  credits := #[20, 20, 10, 20, 15, 15, 20, 15, 10, 0, 11, 14, 14]
  probes := #[
    [⟨6204,11,4,[(1,4),(6,4),(7,4),(8,4),(9,4),(10,4)]⟩,⟨6348,11,4,[(1,4),(4,4),(5,4),(8,4),(9,4),(10,4)]⟩],
    [⟨6204,11,4,[(0,4),(6,4),(7,4),(8,4),(9,4),(10,4)]⟩,⟨6348,11,4,[(0,4),(4,4),(5,4),(8,4),(9,4),(10,4)]⟩],
    [⟨1331,11,2,[(3,2),(6,2),(7,2),(11,2),(12,2)]⟩,⟨1475,11,2,[(3,2),(4,2),(5,2),(11,2),(12,2)]⟩],
    [⟨1331,11,4,[(2,4),(6,4),(7,4),(11,4),(12,4)]⟩,⟨1475,11,4,[(2,4),(4,4),(5,4),(11,4),(12,4)]⟩],
    [⟨207,11,3,[(5,3),(8,3),(10,3),(11,3),(12,3)]⟩,⟨1475,11,3,[(2,3),(3,3),(5,3),(11,3),(12,3)]⟩,⟨6348,11,3,[(0,3),(1,3),(5,3),(8,3),(10,3)]⟩],
    [⟨207,11,3,[(4,3),(8,3),(10,3),(11,3),(12,3)]⟩,⟨1475,11,3,[(2,3),(3,3),(4,3),(11,3),(12,3)]⟩,⟨6348,11,3,[(0,3),(1,3),(4,3),(8,3),(10,3)]⟩],
    [⟨63,11,4,[(7,4),(8,4),(10,4),(11,4),(12,4)]⟩,⟨1331,11,4,[(2,4),(3,4),(7,4),(11,4),(12,4)]⟩,⟨6204,11,4,[(0,4),(1,4),(7,4),(8,4),(10,4)]⟩],
    [⟨63,11,3,[(6,3),(8,3),(10,3),(11,3),(12,3)]⟩,⟨1331,11,3,[(2,3),(3,3),(6,3),(11,3),(12,3)]⟩,⟨6204,11,3,[(0,3),(1,3),(6,3),(8,3),(10,3)]⟩],
    [⟨63,11,2,[(6,2),(7,2),(10,2),(11,2),(12,2)]⟩,⟨207,11,2,[(4,2),(5,2),(10,2),(11,2),(12,2)]⟩,⟨6204,11,2,[(0,2),(1,2),(6,2),(7,2),(10,2)]⟩,⟨6348,11,2,[(0,2),(1,2),(4,2),(5,2),(10,2)]⟩],
    [],
    [⟨63,11,4,[(6,2),(7,2),(8,2),(11,2),(12,2)]⟩,⟨207,11,4,[(4,2),(5,2),(8,2),(11,2),(12,2)]⟩,⟨541,10,3,[(7,1),(8,3),(11,3),(12,3)]⟩,⟨542,10,3,[(8,3),(11,3),(12,3)]⟩,⟨557,10,3,[(8,3),(11,3),(12,3)]⟩,⟨558,10,3,[(8,3),(11,3),(12,3)]⟩,⟨572,10,4,[(6,3),(7,3),(8,3),(11,2),(12,2)]⟩,⟨575,11,4,[(6,2),(7,2),(8,2),(11,2),(12,2)]⟩,⟨589,10,3,[(4,1),(5,1),(7,1),(8,3),(11,3),(12,3)]⟩,⟨590,10,3,[(4,1),(7,1),(8,3),(11,3),(12,3)]⟩,⟨653,10,3,[(5,1),(8,3),(11,3),(12,3)]⟩,⟨654,10,3,[(4,1),(8,3),(11,3),(12,3)]⟩,⟨716,10,4,[(4,3),(5,3),(8,3),(11,2),(12,2)]⟩,⟨719,11,4,[(4,2),(5,2),(8,2),(11,2),(12,2)]⟩,⟨6204,11,4,[(0,2),(1,2),(6,2),(7,2),(8,2)]⟩,⟨6348,11,4,[(0,2),(1,2),(4,2),(5,2),(8,2)]⟩],
    [⟨63,11,4,[(6,2),(7,2),(8,2),(10,2),(12,2)]⟩,⟨207,11,4,[(4,2),(5,2),(8,2),(10,2),(12,2)]⟩,⟨575,11,4,[(6,2),(7,2),(8,2),(10,2),(12,2)]⟩,⟨719,11,4,[(4,2),(5,2),(8,2),(10,2),(12,2)]⟩,⟨1331,11,4,[(2,4),(3,4),(6,2),(7,2),(12,2)]⟩,⟨1475,11,4,[(2,4),(3,4),(4,2),(5,2),(12,2)]⟩],
    [⟨63,11,4,[(6,2),(7,2),(8,2),(10,2),(11,2)]⟩,⟨207,11,4,[(4,2),(5,2),(8,2),(10,2),(11,2)]⟩,⟨575,11,4,[(6,2),(7,2),(8,2),(10,2),(11,2)]⟩,⟨719,11,4,[(4,2),(5,2),(8,2),(10,2),(11,2)]⟩,⟨1331,11,4,[(2,4),(3,4),(6,2),(7,2),(11,2)]⟩,⟨1475,11,4,[(2,4),(3,4),(4,2),(5,2),(11,2)]⟩]]
  cap := 4
}

private theorem profile5843511N7679_block_0 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (0+k) && rowsCover profile5843511N7679 (0+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_1 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (128+k) && rowsCover profile5843511N7679 (128+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_2 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (256+k) && rowsCover profile5843511N7679 (256+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_3 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (384+k) && rowsCover profile5843511N7679 (384+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_4 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (512+k) && rowsCover profile5843511N7679 (512+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_5 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (640+k) && rowsCover profile5843511N7679 (640+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_6 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (768+k) && rowsCover profile5843511N7679 (768+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_7 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (896+k) && rowsCover profile5843511N7679 (896+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_8 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1024+k) && rowsCover profile5843511N7679 (1024+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_9 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1152+k) && rowsCover profile5843511N7679 (1152+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_10 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1280+k) && rowsCover profile5843511N7679 (1280+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_11 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1408+k) && rowsCover profile5843511N7679 (1408+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_12 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1536+k) && rowsCover profile5843511N7679 (1536+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_13 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1664+k) && rowsCover profile5843511N7679 (1664+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_14 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1792+k) && rowsCover profile5843511N7679 (1792+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_15 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (1920+k) && rowsCover profile5843511N7679 (1920+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_16 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2048+k) && rowsCover profile5843511N7679 (2048+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_17 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2176+k) && rowsCover profile5843511N7679 (2176+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_18 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2304+k) && rowsCover profile5843511N7679 (2304+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_19 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2432+k) && rowsCover profile5843511N7679 (2432+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_20 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2560+k) && rowsCover profile5843511N7679 (2560+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_21 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2688+k) && rowsCover profile5843511N7679 (2688+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_22 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2816+k) && rowsCover profile5843511N7679 (2816+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_23 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (2944+k) && rowsCover profile5843511N7679 (2944+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_24 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3072+k) && rowsCover profile5843511N7679 (3072+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_25 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3200+k) && rowsCover profile5843511N7679 (3200+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_26 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3328+k) && rowsCover profile5843511N7679 (3328+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_27 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3456+k) && rowsCover profile5843511N7679 (3456+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_28 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3584+k) && rowsCover profile5843511N7679 (3584+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_29 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3712+k) && rowsCover profile5843511N7679 (3712+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_30 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3840+k) && rowsCover profile5843511N7679 (3840+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_31 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (3968+k) && rowsCover profile5843511N7679 (3968+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_32 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4096+k) && rowsCover profile5843511N7679 (4096+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_33 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4224+k) && rowsCover profile5843511N7679 (4224+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_34 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4352+k) && rowsCover profile5843511N7679 (4352+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_35 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4480+k) && rowsCover profile5843511N7679 (4480+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_36 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4608+k) && rowsCover profile5843511N7679 (4608+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_37 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4736+k) && rowsCover profile5843511N7679 (4736+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_38 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4864+k) && rowsCover profile5843511N7679 (4864+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_39 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (4992+k) && rowsCover profile5843511N7679 (4992+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_40 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (5120+k) && rowsCover profile5843511N7679 (5120+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_41 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (5248+k) && rowsCover profile5843511N7679 (5248+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_42 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (5376+k) && rowsCover profile5843511N7679 (5376+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_43 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (5504+k) && rowsCover profile5843511N7679 (5504+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_44 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (5632+k) && rowsCover profile5843511N7679 (5632+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_45 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (5760+k) && rowsCover profile5843511N7679 (5760+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_46 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (5888+k) && rowsCover profile5843511N7679 (5888+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_47 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6016+k) && rowsCover profile5843511N7679 (6016+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_48 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6144+k) && rowsCover profile5843511N7679 (6144+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_49 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6272+k) && rowsCover profile5843511N7679 (6272+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_50 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6400+k) && rowsCover profile5843511N7679 (6400+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_51 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6528+k) && rowsCover profile5843511N7679 (6528+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_52 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6656+k) && rowsCover profile5843511N7679 (6656+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_53 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6784+k) && rowsCover profile5843511N7679 (6784+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_54 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (6912+k) && rowsCover profile5843511N7679 (6912+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_55 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7040+k) && rowsCover profile5843511N7679 (7040+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_56 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7168+k) && rowsCover profile5843511N7679 (7168+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_57 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7296+k) && rowsCover profile5843511N7679 (7296+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_58 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7424+k) && rowsCover profile5843511N7679 (7424+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_59 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7552+k) && rowsCover profile5843511N7679 (7552+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_60 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7680+k) && rowsCover profile5843511N7679 (7680+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_61 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7808+k) && rowsCover profile5843511N7679 (7808+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_62 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (7936+k) && rowsCover profile5843511N7679 (7936+k)) = true := by decide +kernel

private theorem profile5843511N7679_block_63 : (List.range 128).all (fun k =>
    lowMaskOK profile5843511N7679 (8064+k) && rowsCover profile5843511N7679 (8064+k)) = true := by decide +kernel

private theorem profile5843511N7679_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK profile5843511N7679 m = true ∧ rowsCover profile5843511N7679 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK profile5843511N7679 (128*i+j) &&
        rowsCover profile5843511N7679 (128*i+j)) = true := by
    interval_cases i
    · exact profile5843511N7679_block_0
    · exact profile5843511N7679_block_1
    · exact profile5843511N7679_block_2
    · exact profile5843511N7679_block_3
    · exact profile5843511N7679_block_4
    · exact profile5843511N7679_block_5
    · exact profile5843511N7679_block_6
    · exact profile5843511N7679_block_7
    · exact profile5843511N7679_block_8
    · exact profile5843511N7679_block_9
    · exact profile5843511N7679_block_10
    · exact profile5843511N7679_block_11
    · exact profile5843511N7679_block_12
    · exact profile5843511N7679_block_13
    · exact profile5843511N7679_block_14
    · exact profile5843511N7679_block_15
    · exact profile5843511N7679_block_16
    · exact profile5843511N7679_block_17
    · exact profile5843511N7679_block_18
    · exact profile5843511N7679_block_19
    · exact profile5843511N7679_block_20
    · exact profile5843511N7679_block_21
    · exact profile5843511N7679_block_22
    · exact profile5843511N7679_block_23
    · exact profile5843511N7679_block_24
    · exact profile5843511N7679_block_25
    · exact profile5843511N7679_block_26
    · exact profile5843511N7679_block_27
    · exact profile5843511N7679_block_28
    · exact profile5843511N7679_block_29
    · exact profile5843511N7679_block_30
    · exact profile5843511N7679_block_31
    · exact profile5843511N7679_block_32
    · exact profile5843511N7679_block_33
    · exact profile5843511N7679_block_34
    · exact profile5843511N7679_block_35
    · exact profile5843511N7679_block_36
    · exact profile5843511N7679_block_37
    · exact profile5843511N7679_block_38
    · exact profile5843511N7679_block_39
    · exact profile5843511N7679_block_40
    · exact profile5843511N7679_block_41
    · exact profile5843511N7679_block_42
    · exact profile5843511N7679_block_43
    · exact profile5843511N7679_block_44
    · exact profile5843511N7679_block_45
    · exact profile5843511N7679_block_46
    · exact profile5843511N7679_block_47
    · exact profile5843511N7679_block_48
    · exact profile5843511N7679_block_49
    · exact profile5843511N7679_block_50
    · exact profile5843511N7679_block_51
    · exact profile5843511N7679_block_52
    · exact profile5843511N7679_block_53
    · exact profile5843511N7679_block_54
    · exact profile5843511N7679_block_55
    · exact profile5843511N7679_block_56
    · exact profile5843511N7679_block_57
    · exact profile5843511N7679_block_58
    · exact profile5843511N7679_block_59
    · exact profile5843511N7679_block_60
    · exact profile5843511N7679_block_61
    · exact profile5843511N7679_block_62
    · exact profile5843511N7679_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

theorem profile5843511N7679_checked : CheckedProfile profile5843511N7679 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,fun _ hs => profile5843511N7679_all_masks hs,by decide +kernel⟩
  have h : ∀ i : Fin 13, ((profile5843511N7679.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms profile5843511N7679_checked
end Erdos151.Order67.RankElevenLowWord
