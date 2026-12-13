import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part3_rows_0 : List (Nat × Nat) := [(9077583283233,1), (9077583317057,2), (9077585481793,3), (9079837889601,4), (9078657025057,1), (9078657057825,1), (9078659154977,1), (9079801054241,1), (9078657025056,1), (9078657058881,2), (9078659223617,3), (9079837922369,4)]

private theorem packed_4_0_part3_check_0 :
    packed_4_0_part3_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_1 : List (Nat × Nat) := [(9078657058882,2), (9078659156034,2), (9079801055298,2), (9078657058880,2), (9078659223618,3), (9079837922370,4), (9078659223682,3), (9079801122946,3), (9078659223616,3), (9079837922434,4), (9079837957282,4), (9079837922368,4)]

private theorem packed_4_0_part3_check_1 :
    packed_4_0_part3_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_2 : List (Nat × Nat) := [(10175987647521,1), (10175987648578,2), (10175989813314,3), (10179349483586,4), (11275499242529,1), (11275499276353,2), (11275501441089,3), (11278861111361,4), (12375010870305,1), (12375010903073,1), (12375013000225,1), (12378267780129,1)]

private theorem packed_4_0_part3_check_2 :
    packed_4_0_part3_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_3 : List (Nat × Nat) := [(12375010870304,1), (12375010904129,2), (12375013068865,3), (12378372739137,4), (12375010904130,2), (12375013001282,2), (12378267781186,2), (12375010904128,2), (12375013068866,3), (12378372739138,4), (12375013068930,3), (12378267848834,3)]

private theorem packed_4_0_part3_check_3 :
    packed_4_0_part3_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_4 : List (Nat × Nat) := [(12375013068864,3), (12378372739202,4), (12378372838530,4), (12378372739136,4), (13474455389217,1), (13474455423041,2), (13474524694593,3), (13477884364865,4), (14573967016993,1), (14573967049761,1), (14574034158625,1), (14577288938529,1)]

private theorem packed_4_0_part3_check_4 :
    packed_4_0_part3_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_5 : List (Nat × Nat) := [(14573967016992,1), (14573967050817,2), (14574036322369,3), (14577395992641,4), (14573967050818,2), (14574034159682,2), (14577288939586,2), (14573967050816,2), (14574036322370,3), (14577395992642,4), (14574036324418,3), (14577291104322,3)]

private theorem packed_4_0_part3_check_5 :
    packed_4_0_part3_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_6 : List (Nat × Nat) := [(14574036322368,3), (14577395994690,4), (14577396094018,4), (14577395992640,4), (15673477596193,1), (15673478644769,1), (15673545753633,1), (15676800533537,1), (15673477596192,1), (15673478678561,2), (15673547950113,3), (15676907620385,4)]

private theorem packed_4_0_part3_check_6 :
    packed_4_0_part3_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_7 : List (Nat × Nat) := [(15673478678593,2), (15673545787457,2), (15676800567361,2), (15673478678560,2), (15673547950145,3), (15676907620417,4), (15673547952193,3), (15676802732097,3), (15673547950112,3), (15676907622465,4), (15676907721793,4), (15676907620384,4)]

private theorem packed_4_0_part3_check_7 :
    packed_4_0_part3_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_8 : List (Nat × Nat) := [(9077615789089,1), (9077616871457,2), (9077619036193,3), (9079837890593,4), (9078689530913,1), (9078690579489,1), (9078692676641,1), (9079802070049,1), (9078689530912,1), (9078690613281,2), (9078692778017,3), (9079837923361,4)]

private theorem packed_4_0_part3_check_8 :
    packed_4_0_part3_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_9 : List (Nat × Nat) := [(9078690613313,2), (9078692710465,2), (9079802103873,2), (9078690613280,2), (9078692778049,3), (9079837923393,4), (9078692778113,3), (9079802171521,3), (9078692778016,3), (9079837923457,4), (9079837957313,4), (9079837923360,4)]

private theorem packed_4_0_part3_check_9 :
    packed_4_0_part3_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_10 : List (Nat × Nat) := [(10177061356577,1), (10177061390401,2), (10177063555137,3), (10179349516353,4), (11276571935777,1), (11276573018145,2), (11276575182881,3), (11278861144097,4), (12376083563553,1), (12376084612129,1), (12376086709281,1), (12378301301793,1)]

private theorem packed_4_0_part3_check_10 :
    packed_4_0_part3_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part3_rows_11 : List (Nat × Nat) := [(12376083563552,1), (12376084645921,2), (12376086810657,3), (12378372771873,4), (12376084645953,2), (12376086743105,2), (12378301335617,2), (12376084645920,2), (12376086810689,3), (12378372771905,4), (12376086810753,3), (12378301403265,3)]

private theorem packed_4_0_part3_check_11 :
    packed_4_0_part3_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part3_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part3_rows_0,
  packed_4_0_part3_rows_1,
  packed_4_0_part3_rows_2,
  packed_4_0_part3_rows_3,
  packed_4_0_part3_rows_4,
  packed_4_0_part3_rows_5,
  packed_4_0_part3_rows_6,
  packed_4_0_part3_rows_7,
  packed_4_0_part3_rows_8,
  packed_4_0_part3_rows_9,
  packed_4_0_part3_rows_10,
  packed_4_0_part3_rows_11]

theorem packed_4_0_part3_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part3_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part3_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part3_check_0
    · exact packed_4_0_part3_check_1
    · exact packed_4_0_part3_check_2
    · exact packed_4_0_part3_check_3
    · exact packed_4_0_part3_check_4
    · exact packed_4_0_part3_check_5
    · exact packed_4_0_part3_check_6
    · exact packed_4_0_part3_check_7
    · exact packed_4_0_part3_check_8
    · exact packed_4_0_part3_check_9
    · exact packed_4_0_part3_check_10
    · exact packed_4_0_part3_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part3_checked
end Erdos151.Order67.RankTwelveSupport
