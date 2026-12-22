import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_13_rows_0 : List (Nat × Nat) := [(283606321185,4), (567074162721,5), (558618445857,4), (567208380449,5), (567212574753,84), (558618511393,4), (567208445985,5), (567212640289,84), (567212642337,84), (558618511425,4), (567208446017,5), (567212640321,84)]

private theorem packed_5_13_check_0 :
    packed_5_13_rows_0.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_1 : List (Nat × Nat) := [(567212642369,84), (567212642370,84), (558618512449,4), (567208447041,5), (567212641345,84), (567212642401,84), (567212642402,84), (558619560001,4), (567209494593,5), (567212673089,84), (567212675137,84), (567212675138,84)]

private theorem packed_5_13_check_1 :
    packed_5_13_rows_1.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_2 : List (Nat × Nat) := [(558620608545,4), (567210543137,5), (567212705825,84), (567212707873,84), (567212707905,84), (558621657121,65), (567211591713,81), (567212738593,1345), (567212740641,1345), (558621657153,66), (567211591745,82), (567212738625,1346)]

private theorem packed_5_13_check_2 :
    packed_5_13_rows_2.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_3 : List (Nat × Nat) := [(558621659201,67), (567211593793,83), (558622806081,4), (567212740673,84), (558621657120,4), (567481176129,5), (567211591712,5), (567212776513,84), (567481211969,84), (567212738592,84), (567212740737,1347), (567212776577,84)]

private theorem packed_5_13_check_3 :
    packed_5_13_rows_3.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_4 : List (Nat × Nat) := [(567481212033,84), (567212740640,84), (567212740674,1346), (567212740738,1347), (567212776578,84), (567481212034,84), (567212740672,84), (833362135073,4), (841952069665,5), (842086287393,84), (842086352929,84), (842086352961,84)]

private theorem packed_5_13_check_4 :
    packed_5_13_rows_4.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_5 : List (Nat × Nat) := [(567212642403,84), (567212675170,84), (567212707937,84), (567212740705,1345), (567212740706,1346), (567212740739,1347), (567212776579,84), (567481212035,84), (567212740704,84), (842086353985,84), (567212676162,84), (567212708929,84)]

private theorem packed_5_13_check_5 :
    packed_5_13_rows_5.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_6 : List (Nat × Nat) := [(567212741697,1345), (567212741698,1346), (567212741762,1347), (567212776610,84), (567481212066,84), (567212741696,84), (842087401537,84), (567212709921,84), (567212742689,1345), (567212742721,1346), (567212742785,1347), (567212776641,84)]

private theorem packed_5_13_check_6 :
    packed_5_13_rows_6.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_7 : List (Nat × Nat) := [(567481212097,84), (567212742688,84), (842088450081,84), (567212743713,1345), (567212743745,21537), (567212743809,21553), (567212776673,1345), (567481212129,1345), (567212743712,1345), (567212743746,1346), (567212743810,21554), (567212776674,1346)]

private theorem packed_5_13_check_7 :
    packed_5_13_rows_7.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_8 : List (Nat × Nat) := [(567481212130,1346), (567212743744,1346), (567212743812,1347), (567212776676,1347), (567481212132,1347), (567212743808,1347), (567212777703,101), (567481213159,84), (567212776672,84), (567489601767,100), (567481212128,84), (567212743680,84)]

private theorem packed_5_13_check_8 :
    packed_5_13_rows_8.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

private def packed_5_13_rows_9 : List (Nat × Nat) := [(842089498657,1345), (842089498689,1346), (842089500737,1347), (842090647617,84), (842359083073,84), (842089498656,84), (850542004257,84)]

private theorem packed_5_13_check_9 :
    packed_5_13_rows_9.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by decide +kernel

def packed_5_13_blocks : List (List (Nat × Nat)) := [
  packed_5_13_rows_0,
  packed_5_13_rows_1,
  packed_5_13_rows_2,
  packed_5_13_rows_3,
  packed_5_13_rows_4,
  packed_5_13_rows_5,
  packed_5_13_rows_6,
  packed_5_13_rows_7,
  packed_5_13_rows_8,
  packed_5_13_rows_9]

theorem packed_5_13_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_13_blocks.flatten) :
    packedCutCheck 5 7594776 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 7594776 z.1 z.2) = true := by
    simp only [packed_5_13_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_5_13_check_0
    · exact packed_5_13_check_1
    · exact packed_5_13_check_2
    · exact packed_5_13_check_3
    · exact packed_5_13_check_4
    · exact packed_5_13_check_5
    · exact packed_5_13_check_6
    · exact packed_5_13_check_7
    · exact packed_5_13_check_8
    · exact packed_5_13_check_9
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_13_checked
end Erdos151.Order67.RankTwelveSupport
