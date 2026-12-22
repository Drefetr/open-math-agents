import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part8_rows_0 : List (Nat × Nat) := [(254057013871616,6), (254129055237153,67), (254128954573856,5), (254125733348352,6), (254022654132224,7), (254058122216481,33), (254126841693217,33), (254058121167904,33), (254128989176865,1), (254126840644640,1), (254058087613440,1), (254129056285729,49)]

private theorem packed_3_0_part8_check_0 :
    packed_3_0_part8_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_1 : List (Nat × Nat) := [(254128988128288,1), (254126807090176,1), (254057013870592,1), (254129058382881,49), (254129055237152,49), (254128954573824,1), (254125733347328,1), (254022654099456,1), (254058122249249,65), (254126841725985,33), (254058122216480,33), (254128989209633,33)]

private theorem packed_3_0_part8_check_1 :
    packed_3_0_part8_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_2 : List (Nat × Nat) := [(254126841693216,33), (254058121167872,33), (254129056318497,49), (254128989176864,1), (254126840644608,1), (254058087612416,1), (254129058415649,49), (254129056285728,49), (254128988128256,1), (254126807089152,1), (254057013837824,1), (254129058481185,65)]

private theorem packed_3_0_part8_check_2 :
    packed_3_0_part8_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_3 : List (Nat × Nat) := [(254129058382880,49), (254129055237120,49), (254128954572800,1), (254125733314560,1), (254058122250273,4), (254126841727009,12), (254058122249248,5), (254128989210657,2), (254126841725984,2), (254058122216448,2), (254129056319521,50), (254128989209632,2)]

private theorem packed_3_0_part8_check_3 :
    packed_3_0_part8_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_4 : List (Nat × Nat) := [(254126841693184,2), (254058121166848,2), (254129058416673,3), (254129056318496,3), (254129058482209,12), (254129058415648,3), (254129056285696,3), (254129058484257,4), (254129058481184,5), (254129058382848,3), (254129055236096,3), (254058122250305,4)]

private theorem packed_3_0_part8_check_4 :
    packed_3_0_part8_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_5 : List (Nat × Nat) := [(254126841727041,12), (254058122250272,5), (254128989210689,12), (254126841727008,12), (254058122249216,6), (254129056319553,50), (254128989210656,2), (254126841725952,2), (254058122215424,2), (254129058416705,50), (254129056319520,50), (254128989209600,2)]

private theorem packed_3_0_part8_check_5 :
    packed_3_0_part8_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_6 : List (Nat × Nat) := [(254126841692160,2), (254058121134080,2), (254129058482241,12), (254129058416672,3), (254129056318464,3), (254129058484289,12), (254129058482208,12), (254129058415616,3), (254129056284672,3), (254129058484353,4), (254129058484256,5), (254129058481152,6)]

private theorem packed_3_0_part8_check_6 :
    packed_3_0_part8_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_7 : List (Nat × Nat) := [(254129058381824,3), (254129055203328,3), (254058122250306,4), (254126841727042,4), (254058122250304,5), (254128989210690,4), (254126841727040,5), (254058122250240,6), (254129056319554,67), (254128989210688,5), (254126841726976,6), (254058122248192,7)]

private theorem packed_3_0_part8_check_7 :
    packed_3_0_part8_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_8 : List (Nat × Nat) := [(254129058416706,50), (254129056319552,50), (254128989210624,2), (254126841724928,2), (254058122182656,2), (254129058482242,66), (254129058416704,50), (254129056319488,50), (254128989208576,2), (254126841659392,2), (254129058484290,4), (254129058482240,5)]

private theorem packed_3_0_part8_check_8 :
    packed_3_0_part8_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part8_rows_9 : List (Nat × Nat) := [(254129058416640,3), (254129056317440,3), (254129058484354,4), (254129058484288,5), (254129058482176,6), (254129058414592,3), (254129056251904,3), (254129058484356,4), (254129058484352,5), (254129058484224,6), (254129058480128,7), (254129058349056,3)]

private theorem packed_3_0_part8_check_9 :
    packed_3_0_part8_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part8_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part8_rows_0,
  packed_3_0_part8_rows_1,
  packed_3_0_part8_rows_2,
  packed_3_0_part8_rows_3,
  packed_3_0_part8_rows_4,
  packed_3_0_part8_rows_5,
  packed_3_0_part8_rows_6,
  packed_3_0_part8_rows_7,
  packed_3_0_part8_rows_8,
  packed_3_0_part8_rows_9]

theorem packed_3_0_part8_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part8_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part8_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part8_check_0
    · exact packed_3_0_part8_check_1
    · exact packed_3_0_part8_check_2
    · exact packed_3_0_part8_check_3
    · exact packed_3_0_part8_check_4
    · exact packed_3_0_part8_check_5
    · exact packed_3_0_part8_check_6
    · exact packed_3_0_part8_check_7
    · exact packed_3_0_part8_check_8
    · exact packed_3_0_part8_check_9
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part8_checked
end Erdos151.Order67.RankTwelveSupport
