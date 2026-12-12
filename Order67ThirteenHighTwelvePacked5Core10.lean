import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_10_rows_0 : List (Nat × Nat) := [(567074162721,5), (567208380449,5), (567212574753,5), (567208445985,5), (567212640289,5), (567212642337,5), (567208446017,5), (567212640321,5), (567212642369,5), (567212642370,5), (567208447041,5), (567212641345,5)]

private theorem packed_5_10_check_0 :
    packed_5_10_rows_0.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_1 : List (Nat × Nat) := [(567212642401,5), (567212642402,5), (567209494593,5), (567212673089,5), (567212675137,5), (567212675138,5), (567210543137,5), (567212705825,5), (567212707873,5), (567212707905,5), (567211591713,5), (567212738593,5)]

private theorem packed_5_10_check_1 :
    packed_5_10_rows_1.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_2 : List (Nat × Nat) := [(567212740641,5), (567211591745,5), (567212738625,5), (567211593793,5), (558622806081,4), (567212740673,5), (567481176129,9), (567211591712,5), (567212776513,84), (567481211969,5), (567212738592,5), (567212740737,5)]

private theorem packed_5_10_check_2 :
    packed_5_10_rows_2.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_3 : List (Nat × Nat) := [(567212776577,84), (567481212033,5), (567212740640,5), (567212740674,5), (567212740738,5), (567212776578,84), (567481212034,6), (567212740672,5), (567275554849,5), (567279749153,5), (567279751201,5), (567279751233,5)]

private theorem packed_5_10_check_3 :
    packed_5_10_rows_3.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_4 : List (Nat × Nat) := [(567342598177,5), (567346792481,5), (567346858017,5), (567346858049,5), (567409706017,5), (567413900321,5), (567413965857,5), (567409707041,5), (567413901345,5), (567409772577,5), (565065156641,4), (567413966881,5)]

private theorem packed_5_10_check_4 :
    packed_5_10_rows_4.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_5 : List (Nat × Nat) := [(567487367201,5), (567409706016,5), (567414097953,84), (567487498273,5), (567413900320,5), (567413968929,5), (567414100001,84), (567487500321,5), (567413965856,5), (567413966913,5), (567413968961,5), (567414100033,84)]

private theorem packed_5_10_check_5 :
    packed_5_10_rows_5.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_6 : List (Nat × Nat) := [(567487500353,5), (567413966880,5), (601568184385,5), (601572378689,5), (601572380737,5), (601572380738,5), (567212642403,5), (567212675170,5), (567212707937,5), (567212740705,5), (567212740706,5), (567212740739,5)]

private theorem packed_5_10_check_6 :
    packed_5_10_rows_6.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_7 : List (Nat × Nat) := [(567212776579,84), (567481212035,7), (567212740704,5), (567279751265,5), (567346859073,5), (567413967905,5), (567413967937,5), (567413968993,5), (567414100065,84), (567487500385,5), (567413967904,5), (601572380770,5)]

private theorem packed_5_10_check_7 :
    packed_5_10_rows_7.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_8 : List (Nat × Nat) := [(567212676162,5), (567212708929,5), (567212741697,5), (567212741698,5), (567212741762,5), (567212776610,84), (567481212066,6), (567212741696,5), (567279784001,5), (567346890817,5), (567413999649,5), (567413999681,5)]

private theorem packed_5_10_check_8 :
    packed_5_10_rows_8.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_9 : List (Nat × Nat) := [(567414001729,5), (567414101057,84), (567487501377,5), (567413999648,5), (601572413506,5), (567212709921,5), (567212742689,5), (567212742721,5), (567212742785,5), (567212776641,84), (567481212097,8), (567212742688,5)]

private theorem packed_5_10_check_9 :
    packed_5_10_rows_9.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_10 : List (Nat × Nat) := [(567279816737,5), (567346923553,5), (567414031393,5), (567414032417,5), (567414034465,5), (567414102049,84), (567487502369,5), (567414031392,5), (601572446273,5), (567212743713,81), (567212743745,5), (567212743809,5)]

private theorem packed_5_10_check_10 :
    packed_5_10_rows_10.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_11 : List (Nat × Nat) := [(567212776673,84), (567481212129,6), (567212743712,5), (567212743746,82), (567212743810,5), (567212776674,84), (567481212130,6), (567212743744,5), (567212743812,83), (567212776676,84), (567481212132,6), (567212743808,5)]

private theorem packed_5_10_check_11 :
    packed_5_10_rows_11.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_12 : List (Nat × Nat) := [(567212777703,69), (567481213159,100), (567212776672,84), (567489601767,6), (567481212128,7), (567212743680,5), (567279849505,5), (567279849537,5), (567279849601,5), (567279885441,84), (567483309185,7), (567279849504,5)]

private theorem packed_5_10_check_12 :
    packed_5_10_rows_12.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_13 : List (Nat × Nat) := [(567346956321,5), (567346956353,5), (567346958401,5), (567346994241,84), (567485406273,7), (567346956320,5), (567414064161,81), (567414065185,5), (567414067233,5), (567414103073,84), (567487503393,5), (567414064160,5)]

private theorem packed_5_10_check_13 :
    packed_5_10_rows_13.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_14 : List (Nat × Nat) := [(567414065217,82), (567414067265,5), (567414103105,84), (567487503425,5), (567414065184,5), (567414067329,83), (567414103169,84), (567487503489,5), (567414067232,5), (567414104289,101), (567487504609,84), (567414103072,84)]

private theorem packed_5_10_check_14 :
    packed_5_10_rows_14.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_15 : List (Nat × Nat) := [(567489798369,7), (567487503392,5), (567414064128,5), (601572479041,5), (601572479042,5), (601572479106,5), (601572514946,84), (601840950402,8), (601572479040,5), (567281848353,5), (567348955169,5), (567416063009,5)]

private theorem packed_5_10_check_15 :
    packed_5_10_rows_15.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_16 : List (Nat × Nat) := [(567416064033,5), (567416066081,5), (567416197153,84), (567487565857,5), (567416063008,5), (601639489601,5), (567350986785,5), (567418094625,5), (567418095649,5), (567418161185,5), (567418292257,84), (567487629345,5)]

private theorem packed_5_10_check_16 :
    packed_5_10_rows_16.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_17 : List (Nat × Nat) := [(567418094624,5), (601706596417,5), (567420159009,81), (567420191777,5), (567420257313,5), (567420388385,84), (567487693857,5), (567420159008,5), (567420192801,82), (567420258337,5), (567420389409,84), (567487694881,5)]

private theorem packed_5_10_check_17 :
    packed_5_10_rows_17.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_18 : List (Nat × Nat) := [(567420191776,5), (567420260385,83), (567420391457,84), (567487696929,5), (567420257312,5), (567420395553,69), (567487701025,84), (567420388384,84), (567489804321,8), (567487693856,5), (567420158976,5), (601773705249,5)]

private theorem packed_5_10_check_18 :
    packed_5_10_rows_18.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

private def packed_5_10_rows_19 : List (Nat × Nat) := [(601773705281,5), (601773707329,5), (601773838401,84), (601847238721,5), (601773705248,5), (602646122562,5)]

private theorem packed_5_10_check_19 :
    packed_5_10_rows_19.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by decide +kernel

def packed_5_10_blocks : List (List (Nat × Nat)) := [
  packed_5_10_rows_0,
  packed_5_10_rows_1,
  packed_5_10_rows_2,
  packed_5_10_rows_3,
  packed_5_10_rows_4,
  packed_5_10_rows_5,
  packed_5_10_rows_6,
  packed_5_10_rows_7,
  packed_5_10_rows_8,
  packed_5_10_rows_9,
  packed_5_10_rows_10,
  packed_5_10_rows_11,
  packed_5_10_rows_12,
  packed_5_10_rows_13,
  packed_5_10_rows_14,
  packed_5_10_rows_15,
  packed_5_10_rows_16,
  packed_5_10_rows_17,
  packed_5_10_rows_18,
  packed_5_10_rows_19]

theorem packed_5_10_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_10_blocks.flatten) :
    packedCutCheck 5 15254024 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 15254024 z.1 z.2) = true := by
    simp only [packed_5_10_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_5_10_check_0
    · exact packed_5_10_check_1
    · exact packed_5_10_check_2
    · exact packed_5_10_check_3
    · exact packed_5_10_check_4
    · exact packed_5_10_check_5
    · exact packed_5_10_check_6
    · exact packed_5_10_check_7
    · exact packed_5_10_check_8
    · exact packed_5_10_check_9
    · exact packed_5_10_check_10
    · exact packed_5_10_check_11
    · exact packed_5_10_check_12
    · exact packed_5_10_check_13
    · exact packed_5_10_check_14
    · exact packed_5_10_check_15
    · exact packed_5_10_check_16
    · exact packed_5_10_check_17
    · exact packed_5_10_check_18
    · exact packed_5_10_check_19
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_10_checked
end Erdos151.Order67.RankTwelveSupport
