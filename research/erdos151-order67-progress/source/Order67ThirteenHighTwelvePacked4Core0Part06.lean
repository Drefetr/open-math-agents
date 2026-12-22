import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part6_rows_0 : List (Nat × Nat) := [(15675591525409,11), (15675625079841,11), (15675692188705,11), (15676866593825,10), (15675591525408,11), (15675626128417,1), (15675693237281,1), (15676867642401,1), (15675625079840,1), (15675695334433,1), (15676869739553,1), (15675692188704,1)]

private theorem packed_4_0_part6_check_0 :
    packed_4_0_part6_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_1 : List (Nat × Nat) := [(15676906439713,1), (15676866593824,1), (15675591525376,1), (15675626161185,2), (15675695432737,3), (15676907684897,4), (15675626162209,11), (15675693271073,2), (15676867676193,2), (15675626161184,2), (15675695433761,3), (15676907685921,4)]

private theorem packed_4_0_part6_check_1 :
    packed_4_0_part6_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_2 : List (Nat × Nat) := [(15675695435809,11), (15676869840929,3), (15675695432736,3), (15676907687969,4), (15676907723809,7), (15676907684896,4), (15675626162241,5), (15675693271105,5), (15676867676225,10), (15675626162208,6), (15675695368257,2), (15676869773377,2)]

private theorem packed_4_0_part6_check_2 :
    packed_4_0_part6_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_3 : List (Nat × Nat) := [(15675693271072,2), (15676906473537,2), (15676867676192,2), (15675626161152,2), (15675695433793,3), (15676907685953,4), (15675695435841,5), (15676869840961,3), (15675695433760,3), (15676907688001,4), (15676907723841,7), (15676907685920,4)]

private theorem packed_4_0_part6_check_3 :
    packed_4_0_part6_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_4 : List (Nat × Nat) := [(15675695435905,5), (15676869841025,10), (15675695435808,6), (15676906541185,3), (15676869840928,3), (15675695432704,3), (15676907688065,4), (15676907723905,7), (15676907687968,4), (15676907725025,5), (15676907723808,6), (15676907684864,4)]

private theorem packed_4_0_part6_check_4 :
    packed_4_0_part6_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_5 : List (Nat × Nat) := [(10209273644065,1), (10209273645122,2), (10209275809858,3), (10213709189186,4), (11308785239073,1), (11308785272897,2), (11308787437633,3), (11313220816961,4), (12408296866849,1), (12408296899617,1), (12408298996769,1), (12412593964065,1)]

private theorem packed_4_0_part6_check_5 :
    packed_4_0_part6_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_6 : List (Nat × Nat) := [(12408296866848,1), (12408296900673,2), (12408299065409,3), (12412732444737,4), (12408296900674,2), (12408298997826,2), (12412593965122,2), (12408296900672,2), (12408299065410,3), (12412732444738,4), (12408299065474,3), (12412594032770,3)]

private theorem packed_4_0_part6_check_6 :
    packed_4_0_part6_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_7 : List (Nat × Nat) := [(12408299065408,3), (12412732444802,4), (12412732575874,4), (12412732444736,4), (13507741385761,1), (13507741419585,2), (13507810691137,3), (13512244070465,4), (14607253013537,1), (14607253046305,1), (14607320155169,1), (14611615122465,1)]

private theorem packed_4_0_part6_check_7 :
    packed_4_0_part6_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_8 : List (Nat × Nat) := [(14607253013536,1), (14607253047361,2), (14607322318913,3), (14611755698241,4), (14607253047362,2), (14607320156226,2), (14611615123522,2), (14607253047360,2), (14607322318914,3), (14611755698242,4), (14607322320962,3), (14611617288258,3)]

private theorem packed_4_0_part6_check_8 :
    packed_4_0_part6_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_9 : List (Nat × Nat) := [(14607322318912,3), (14611755700290,4), (14611755831362,4), (14611755698240,4), (15706763592737,1), (15706764641313,1), (15706831750177,1), (15711126717473,1), (15706763592736,1), (15706764675105,2), (15706833946657,3), (15711267325985,4)]

private theorem packed_4_0_part6_check_9 :
    packed_4_0_part6_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_10 : List (Nat × Nat) := [(15706764675137,2), (15706831784001,2), (15711126751297,2), (15706764675104,2), (15706833946689,3), (15711267326017,4), (15706833948737,3), (15711128916033,3), (15706833946656,3), (15711267328065,4), (15711267459137,4), (15711267325984,4)]

private theorem packed_4_0_part6_check_10 :
    packed_4_0_part6_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part6_rows_11 : List (Nat × Nat) := [(11343143928865,1), (11343145011233,2), (11343147175969,3), (11347580555297,4), (12442655556641,1), (12442656605217,1), (12442658702369,1), (12446953669665,1), (12442655556640,1), (12442656639009,2), (12442658803745,3), (12447092183073,4)]

private theorem packed_4_0_part6_check_11 :
    packed_4_0_part6_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part6_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part6_rows_0,
  packed_4_0_part6_rows_1,
  packed_4_0_part6_rows_2,
  packed_4_0_part6_rows_3,
  packed_4_0_part6_rows_4,
  packed_4_0_part6_rows_5,
  packed_4_0_part6_rows_6,
  packed_4_0_part6_rows_7,
  packed_4_0_part6_rows_8,
  packed_4_0_part6_rows_9,
  packed_4_0_part6_rows_10,
  packed_4_0_part6_rows_11]

theorem packed_4_0_part6_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part6_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part6_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part6_check_0
    · exact packed_4_0_part6_check_1
    · exact packed_4_0_part6_check_2
    · exact packed_4_0_part6_check_3
    · exact packed_4_0_part6_check_4
    · exact packed_4_0_part6_check_5
    · exact packed_4_0_part6_check_6
    · exact packed_4_0_part6_check_7
    · exact packed_4_0_part6_check_8
    · exact packed_4_0_part6_check_9
    · exact packed_4_0_part6_check_10
    · exact packed_4_0_part6_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part6_checked
end Erdos151.Order67.RankTwelveSupport
