import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part3_rows_0 : List (Nat × Nat) := [(250759587333152,2), (248560563028992,2), (250830521435169,3), (250830523532321,3), (250830521402400,3), (250830523597857,4), (250830523499552,3), (250830520353792,3), (248560564111393,4), (250759587366945,76), (248560564110368,5), (250828306843681,2)]

private theorem packed_3_0_part3_check_0 :
    packed_3_0_part3_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_1 : List (Nat × Nat) := [(250759587365920,2), (248560564077568,2), (250830454327329,2), (250828306842656,2), (250759587333120,2), (248560563027968,2), (250830521436193,3), (250830523533345,3), (250830521435168,3), (250830523598881,70), (250830523532320,3), (250830521402368,3)]

private theorem packed_3_0_part3_check_1 :
    packed_3_0_part3_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_2 : List (Nat × Nat) := [(250830523600929,4), (250830523597856,5), (250830523499520,3), (250830520352768,3), (248560564111425,4), (250759587366977,84), (248560564111392,5), (250828306843713,84), (250759587366944,101), (248560564110336,6), (250830454327361,2), (250828306843680,2)]

private theorem packed_3_0_part3_check_2 :
    packed_3_0_part3_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_3 : List (Nat × Nat) := [(250759587365888,2), (248560564076544,2), (250830521436225,50), (250830454327328,2), (250828306842624,2), (250759587332096,2), (248560562995200,2), (250830523533377,3), (250830521436192,3), (250830523598913,84), (250830523533344,3), (250830521435136,3)]

private theorem packed_3_0_part3_check_3 :
    packed_3_0_part3_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_4 : List (Nat × Nat) := [(250830523600961,84), (250830523598880,101), (250830523532288,3), (250830521401344,3), (250830523601025,4), (250830523600928,5), (250830523597824,6), (250830523498496,3), (250830520320000,3), (250759587366978,4), (250828306843714,4), (250759587366976,5)]

private theorem packed_3_0_part3_check_4 :
    packed_3_0_part3_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_5 : List (Nat × Nat) := [(250830454327362,4), (250828306843712,5), (250759587366912,6), (250830521436226,50), (250830454327360,2), (250828306843648,2), (250759587364864,2), (250830523533378,50), (250830521436224,50), (250830454327296,2), (250828306841600,2), (250759587299328,2)]

private theorem packed_3_0_part3_check_5 :
    packed_3_0_part3_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_6 : List (Nat × Nat) := [(250830523598914,4), (250830523533376,3), (250830521436160,3), (250830523600962,4), (250830523598912,5), (250830523533312,3), (250830521434112,3), (250830523601026,4), (250830523600960,5), (250830523598848,6), (250830523531264,3), (250830521368576,3)]

private theorem packed_3_0_part3_check_6 :
    packed_3_0_part3_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_7 : List (Nat × Nat) := [(145241869943841,4), (145241903498273,66), (145276296791073,67), (145241869943840,5), (145241904546849,1), (145276297839649,1), (145241903498272,1), (145277372630049,1), (145276296791072,1), (145241869943808,1), (145241904579617,33), (145276297872417,1)]

private theorem packed_3_0_part3_check_7 :
    packed_3_0_part3_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_8 : List (Nat × Nat) := [(145241904546848,1), (145277372662817,1), (145276297839648,1), (145241903498240,1), (145277406250017,49), (145277372630048,1), (145276296791040,1), (145241869942784,1), (145241904580641,2), (145276297873441,2), (145241904579616,2), (145277406251041,3)]

private theorem packed_3_0_part3_check_8 :
    packed_3_0_part3_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_9 : List (Nat × Nat) := [(145277407300641,3), (145277406250016,3), (145241904580673,65), (145276297873473,2), (145241904580640,2), (145277372663873,2), (145276297873440,2), (145241904579584,2), (145277406251073,3), (145277407300673,49), (145277406251040,3), (145277407333473,65)]

private theorem packed_3_0_part3_check_9 :
    packed_3_0_part3_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_10 : List (Nat × Nat) := [(145277407300640,3), (145277406249984,3), (145241904580674,4), (145276297873474,67), (145241904580672,5), (145277372663874,2), (145276297873472,2), (145241904580608,2), (145277406251074,50), (145277372663872,2), (145276297873408,2), (145241904578560,2)]

private theorem packed_3_0_part3_check_10 :
    packed_3_0_part3_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part3_rows_11 : List (Nat × Nat) := [(145277407300674,3), (145277406251072,3), (145277407333474,66), (145277407300672,3), (145277406251008,3), (145277407334499,6), (145277407333472,7), (145277407300608,3), (145277406248960,3), (180425168290849,4), (180425201845281,66), (180460635325473,67)]

private theorem packed_3_0_part3_check_11 :
    packed_3_0_part3_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part3_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part3_rows_0,
  packed_3_0_part3_rows_1,
  packed_3_0_part3_rows_2,
  packed_3_0_part3_rows_3,
  packed_3_0_part3_rows_4,
  packed_3_0_part3_rows_5,
  packed_3_0_part3_rows_6,
  packed_3_0_part3_rows_7,
  packed_3_0_part3_rows_8,
  packed_3_0_part3_rows_9,
  packed_3_0_part3_rows_10,
  packed_3_0_part3_rows_11]

theorem packed_3_0_part3_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part3_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part3_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part3_check_0
    · exact packed_3_0_part3_check_1
    · exact packed_3_0_part3_check_2
    · exact packed_3_0_part3_check_3
    · exact packed_3_0_part3_check_4
    · exact packed_3_0_part3_check_5
    · exact packed_3_0_part3_check_6
    · exact packed_3_0_part3_check_7
    · exact packed_3_0_part3_check_8
    · exact packed_3_0_part3_check_9
    · exact packed_3_0_part3_check_10
    · exact packed_3_0_part3_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part3_checked
end Erdos151.Order67.RankTwelveSupport
