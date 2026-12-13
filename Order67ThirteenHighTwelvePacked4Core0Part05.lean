import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part5_rows_0 : List (Nat × Nat) := [(11277648924704,3), (11278861176961,4), (11278861212801,4), (11278861176864,4), (12377157305377,5), (12377158353953,10), (12377160451105,11), (12378334856225,10), (12377157305376,6), (12377158386721,1), (12377160483873,1), (12378334888993,1)]

private theorem packed_4_0_part5_check_0 :
    packed_4_0_part5_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_1 : List (Nat × Nat) := [(12377158353952,1), (12377160549409,1), (12378334954529,1), (12377160451104,1), (12378371654689,1), (12378334856224,1), (12377157305344,1), (12377158387745,2), (12377160552481,3), (12378372804641,4), (12377158387777,10), (12377160484929,2)]

private theorem packed_4_0_part5_check_1 :
    packed_4_0_part5_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_2 : List (Nat × Nat) := [(12378334890049,2), (12377158387744,2), (12377160552513,3), (12378372804673,4), (12377160552577,11), (12378334957697,3), (12377160552480,3), (12378372804737,4), (12378372840577,7), (12378372804640,4), (12377158387778,5), (12377160484930,11)]

private theorem packed_4_0_part5_check_2 :
    packed_4_0_part5_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_3 : List (Nat × Nat) := [(12378334890050,10), (12377158387776,6), (12377160550466,2), (12378334955586,2), (12377160484928,2), (12378371655746,2), (12378334890048,2), (12377158387712,2), (12377160552514,3), (12378372804674,4), (12377160552578,11), (12378334957698,3)]

private theorem packed_4_0_part5_check_3 :
    packed_4_0_part5_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_4 : List (Nat × Nat) := [(12377160552512,3), (12378372804738,4), (12378372840578,7), (12378372804672,4), (12377160552580,11), (12378334957700,10), (12377160552576,11), (12378371657860,3), (12378334957696,3), (12377160552448,3), (12378372804740,4), (12378372840580,7)]

private theorem packed_4_0_part5_check_4 :
    packed_4_0_part5_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_5 : List (Nat × Nat) := [(12378372804736,4), (12378372841700,5), (12378372840576,6), (12378372804608,4), (13476601824289,1), (13476602872865,1), (13476669981729,1), (13477844386849,1), (13476601824288,1), (13476602906657,2), (13476672178209,3), (13477884430369,4)]

private theorem packed_4_0_part5_check_5 :
    packed_4_0_part5_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_6 : List (Nat × Nat) := [(13476602906689,2), (13476670015553,2), (13477844420673,2), (13476602906656,2), (13476672178241,3), (13477884430401,4), (13476672180289,3), (13477846585409,3), (13476672178208,3), (13477884432449,4), (13477884468289,4), (13477884430368,4)]

private theorem packed_4_0_part5_check_6 :
    packed_4_0_part5_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_7 : List (Nat × Nat) := [(14576113452065,5), (14576114500641,11), (14576181609505,9), (14577356014625,10), (14576113452064,6), (14576114533409,1), (14576181642273,1), (14577356047393,1), (14576114500640,1), (14576183739425,1), (14577358144545,1), (14576181609504,1)]

private theorem packed_4_0_part5_check_7 :
    packed_4_0_part5_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_8 : List (Nat × Nat) := [(14577394844705,1), (14577356014624,1), (14576113452032,1), (14576114534433,2), (14576183805985,3), (14577396058145,4), (14576114534465,11), (14576181643329,2), (14577356048449,2), (14576114534432,2), (14576183806017,3), (14577396058177,4)]

private theorem packed_4_0_part5_check_8 :
    packed_4_0_part5_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_9 : List (Nat × Nat) := [(14576183808065,6), (14577358213185,3), (14576183805984,3), (14577396060225,4), (14577396096065,7), (14577396058144,4), (14576114534466,11), (14576181643330,11), (14577356048450,10), (14576114534464,11), (14576183740482,2), (14577358145602,2)]

private theorem packed_4_0_part5_check_9 :
    packed_4_0_part5_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_10 : List (Nat × Nat) := [(14576181643328,2), (14577394845762,2), (14577356048448,2), (14576114534400,2), (14576183806018,3), (14577396058178,4), (14576183808066,11), (14577358213186,3), (14576183806016,3), (14577396060226,4), (14577396096066,7), (14577396058176,4)]

private theorem packed_4_0_part5_check_10 :
    packed_4_0_part5_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part5_rows_11 : List (Nat × Nat) := [(14576183808130,5), (14577358213250,10), (14576183808064,6), (14577394913410,3), (14577358213184,3), (14576183805952,3), (14577396060290,4), (14577396096130,7), (14577396060224,4), (14577396097250,5), (14577396096064,6), (14577396058112,4)]

private theorem packed_4_0_part5_check_11 :
    packed_4_0_part5_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part5_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part5_rows_0,
  packed_4_0_part5_rows_1,
  packed_4_0_part5_rows_2,
  packed_4_0_part5_rows_3,
  packed_4_0_part5_rows_4,
  packed_4_0_part5_rows_5,
  packed_4_0_part5_rows_6,
  packed_4_0_part5_rows_7,
  packed_4_0_part5_rows_8,
  packed_4_0_part5_rows_9,
  packed_4_0_part5_rows_10,
  packed_4_0_part5_rows_11]

theorem packed_4_0_part5_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part5_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part5_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part5_check_0
    · exact packed_4_0_part5_check_1
    · exact packed_4_0_part5_check_2
    · exact packed_4_0_part5_check_3
    · exact packed_4_0_part5_check_4
    · exact packed_4_0_part5_check_5
    · exact packed_4_0_part5_check_6
    · exact packed_4_0_part5_check_7
    · exact packed_4_0_part5_check_8
    · exact packed_4_0_part5_check_9
    · exact packed_4_0_part5_check_10
    · exact packed_4_0_part5_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part5_checked
end Erdos151.Order67.RankTwelveSupport
