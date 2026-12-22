import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_1_rows : Array Nat := #[0,0,0,0,0,0,0,256,128]
private def nine_1_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_1_picks_0_checked : nine_1_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10)]
private theorem nine_1_picks_8_checked : nine_1_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_16 : List (Nat × Nat) := [(110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10)]
private theorem nine_1_picks_16_checked : nine_1_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_24 : List (Nat × Nat) := [(123,10), (124,10), (125,10), (126,10), (127,10), (143,10), (151,10), (155,10)]
private theorem nine_1_picks_24_checked : nine_1_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_32 : List (Nat × Nat) := [(157,10), (158,10), (159,10), (167,10), (171,10), (173,10), (174,10), (175,10)]
private theorem nine_1_picks_32_checked : nine_1_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_40 : List (Nat × Nat) := [(179,10), (181,10), (182,10), (183,10), (185,10), (186,10), (187,10), (188,10)]
private theorem nine_1_picks_40_checked : nine_1_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_48 : List (Nat × Nat) := [(189,10), (190,10), (191,10), (199,10), (203,10), (205,10), (206,10), (207,10)]
private theorem nine_1_picks_48_checked : nine_1_picks_48.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_56 : List (Nat × Nat) := [(211,10), (213,10), (214,10), (215,10), (217,10), (218,10), (219,10), (220,10)]
private theorem nine_1_picks_56_checked : nine_1_picks_56.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_64 : List (Nat × Nat) := [(221,10), (222,10), (223,10), (227,10), (229,10), (230,10), (231,10), (233,10)]
private theorem nine_1_picks_64_checked : nine_1_picks_64.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_72 : List (Nat × Nat) := [(234,10), (235,10), (236,10), (237,10), (238,10), (239,10), (241,10), (242,10)]
private theorem nine_1_picks_72_checked : nine_1_picks_72.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_80 : List (Nat × Nat) := [(243,10), (244,10), (245,10), (246,10), (247,10), (248,10), (249,10), (250,10)]
private theorem nine_1_picks_80_checked : nine_1_picks_80.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_88 : List (Nat × Nat) := [(251,10), (252,10), (253,10), (254,10), (255,10), (271,10), (279,10), (283,10)]
private theorem nine_1_picks_88_checked : nine_1_picks_88.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_96 : List (Nat × Nat) := [(285,10), (286,10), (287,10), (295,10), (299,10), (301,10), (302,10), (303,10)]
private theorem nine_1_picks_96_checked : nine_1_picks_96.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_104 : List (Nat × Nat) := [(307,10), (309,10), (310,10), (311,10), (313,10), (314,10), (315,10), (316,10)]
private theorem nine_1_picks_104_checked : nine_1_picks_104.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_112 : List (Nat × Nat) := [(317,10), (318,10), (319,10), (327,10), (331,10), (333,10), (334,10), (335,10)]
private theorem nine_1_picks_112_checked : nine_1_picks_112.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_120 : List (Nat × Nat) := [(339,10), (341,10), (342,10), (343,10), (345,10), (346,10), (347,10), (348,10)]
private theorem nine_1_picks_120_checked : nine_1_picks_120.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_128 : List (Nat × Nat) := [(349,10), (350,10), (351,10), (355,10), (357,10), (358,10), (359,10), (361,10)]
private theorem nine_1_picks_128_checked : nine_1_picks_128.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_136 : List (Nat × Nat) := [(362,10), (363,10), (364,10), (365,10), (366,10), (367,10), (369,10), (370,10)]
private theorem nine_1_picks_136_checked : nine_1_picks_136.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_144 : List (Nat × Nat) := [(371,10), (372,10), (373,10), (374,10), (375,10), (376,10), (377,10), (378,10)]
private theorem nine_1_picks_144_checked : nine_1_picks_144.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_picks_152 : List (Nat × Nat) := [(379,10), (380,10), (381,10), (382,10), (383,10)]
private theorem nine_1_picks_152_checked : nine_1_picks_152.all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_1_record : NineConeRecord := ⟨nine_1_rows,nine_1_picks_0 ++ nine_1_picks_8 ++ nine_1_picks_16 ++ nine_1_picks_24 ++ nine_1_picks_32 ++ nine_1_picks_40 ++ nine_1_picks_48 ++ nine_1_picks_56 ++ nine_1_picks_64 ++ nine_1_picks_72 ++ nine_1_picks_80 ++ nine_1_picks_88 ++ nine_1_picks_96 ++ nine_1_picks_104 ++ nine_1_picks_112 ++ nine_1_picks_120 ++ nine_1_picks_128 ++ nine_1_picks_136 ++ nine_1_picks_144 ++ nine_1_picks_152⟩
private theorem nine_1_valid : (nine_1_record.rows == nineExpectedRows 1 && nineRecordCovers nine_1_record && nineRecordReplays nine_1_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_1_picks_0 ++ nine_1_picks_8 ++ nine_1_picks_16 ++ nine_1_picks_24 ++ nine_1_picks_32 ++ nine_1_picks_40 ++ nine_1_picks_48 ++ nine_1_picks_56 ++ nine_1_picks_64 ++ nine_1_picks_72 ++ nine_1_picks_80 ++ nine_1_picks_88 ++ nine_1_picks_96 ++ nine_1_picks_104 ++ nine_1_picks_112 ++ nine_1_picks_120 ++ nine_1_picks_128 ++ nine_1_picks_136 ++ nine_1_picks_144 ++ nine_1_picks_152).all (fun z => positiveTraceRejected (nineDirectRows nine_1_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_1_picks_0_checked, nine_1_picks_8_checked, nine_1_picks_16_checked, nine_1_picks_24_checked, nine_1_picks_32_checked, nine_1_picks_40_checked, nine_1_picks_48_checked, nine_1_picks_56_checked, nine_1_picks_64_checked, nine_1_picks_72_checked, nine_1_picks_80_checked, nine_1_picks_88_checked, nine_1_picks_96_checked, nine_1_picks_104_checked, nine_1_picks_112_checked, nine_1_picks_120_checked, nine_1_picks_128_checked, nine_1_picks_136_checked, nine_1_picks_144_checked, nine_1_picks_152_checked,Bool.true_and]

private def nine_block_1_items : Array NineConeRecord := #[nine_1_record]
theorem nine_block_1_2_covered : NineCovered 1 2 := by
  apply nine_covered_of_block 1 2 nine_block_1_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 1 := List.mem_range.mp hj
  interval_cases j
  · exact nine_1_valid

#print axioms nine_block_1_2_covered
end Erdos151.Order67.RankTwelveSupport
