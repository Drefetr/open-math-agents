import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_0_rows : Array Nat := #[0,0,0,0,0,0,0,0,0]
private def nine_0_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_0_picks_0_checked : nine_0_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10)]
private theorem nine_0_picks_8_checked : nine_0_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_16 : List (Nat × Nat) := [(110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10)]
private theorem nine_0_picks_16_checked : nine_0_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_24 : List (Nat × Nat) := [(123,10), (124,10), (125,10), (126,10), (127,10), (143,10), (151,10), (155,10)]
private theorem nine_0_picks_24_checked : nine_0_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_32 : List (Nat × Nat) := [(157,10), (158,10), (159,10), (167,10), (171,10), (173,10), (174,10), (175,10)]
private theorem nine_0_picks_32_checked : nine_0_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_40 : List (Nat × Nat) := [(179,10), (181,10), (182,10), (183,10), (185,10), (186,10), (187,10), (188,10)]
private theorem nine_0_picks_40_checked : nine_0_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_48 : List (Nat × Nat) := [(189,10), (190,10), (191,10), (199,10), (203,10), (205,10), (206,10), (207,10)]
private theorem nine_0_picks_48_checked : nine_0_picks_48.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_56 : List (Nat × Nat) := [(211,10), (213,10), (214,10), (215,10), (217,10), (218,10), (219,10), (220,10)]
private theorem nine_0_picks_56_checked : nine_0_picks_56.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_64 : List (Nat × Nat) := [(221,10), (222,10), (223,10), (227,10), (229,10), (230,10), (231,10), (233,10)]
private theorem nine_0_picks_64_checked : nine_0_picks_64.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_72 : List (Nat × Nat) := [(234,10), (235,10), (236,10), (237,10), (238,10), (239,10), (241,10), (242,10)]
private theorem nine_0_picks_72_checked : nine_0_picks_72.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_80 : List (Nat × Nat) := [(243,10), (244,10), (245,10), (246,10), (247,10), (248,10), (249,10), (250,10)]
private theorem nine_0_picks_80_checked : nine_0_picks_80.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_88 : List (Nat × Nat) := [(251,10), (252,10), (253,10), (254,10), (255,10), (271,10), (279,10), (283,10)]
private theorem nine_0_picks_88_checked : nine_0_picks_88.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_96 : List (Nat × Nat) := [(285,10), (286,10), (287,10), (295,10), (299,10), (301,10), (302,10), (303,10)]
private theorem nine_0_picks_96_checked : nine_0_picks_96.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_104 : List (Nat × Nat) := [(307,10), (309,10), (310,10), (311,10), (313,10), (314,10), (315,10), (316,10)]
private theorem nine_0_picks_104_checked : nine_0_picks_104.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_112 : List (Nat × Nat) := [(317,10), (318,10), (319,10), (327,10), (331,10), (333,10), (334,10), (335,10)]
private theorem nine_0_picks_112_checked : nine_0_picks_112.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_120 : List (Nat × Nat) := [(339,10), (341,10), (342,10), (343,10), (345,10), (346,10), (347,10), (348,10)]
private theorem nine_0_picks_120_checked : nine_0_picks_120.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_128 : List (Nat × Nat) := [(349,10), (350,10), (351,10), (355,10), (357,10), (358,10), (359,10), (361,10)]
private theorem nine_0_picks_128_checked : nine_0_picks_128.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_136 : List (Nat × Nat) := [(362,10), (363,10), (364,10), (365,10), (366,10), (367,10), (369,10), (370,10)]
private theorem nine_0_picks_136_checked : nine_0_picks_136.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_144 : List (Nat × Nat) := [(371,10), (372,10), (373,10), (374,10), (375,10), (376,10), (377,10), (378,10)]
private theorem nine_0_picks_144_checked : nine_0_picks_144.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_152 : List (Nat × Nat) := [(379,10), (380,10), (381,10), (382,10), (383,10), (391,10), (395,10), (397,10)]
private theorem nine_0_picks_152_checked : nine_0_picks_152.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_160 : List (Nat × Nat) := [(398,10), (399,10), (403,10), (405,10), (406,10), (407,10), (409,10), (410,10)]
private theorem nine_0_picks_160_checked : nine_0_picks_160.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_168 : List (Nat × Nat) := [(411,10), (412,10), (413,10), (414,10), (415,10), (419,10), (421,10), (422,10)]
private theorem nine_0_picks_168_checked : nine_0_picks_168.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_176 : List (Nat × Nat) := [(423,10), (425,10), (426,10), (427,10), (428,10), (429,10), (430,10), (431,10)]
private theorem nine_0_picks_176_checked : nine_0_picks_176.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_184 : List (Nat × Nat) := [(433,10), (434,10), (435,10), (436,10), (437,10), (438,10), (439,10), (440,10)]
private theorem nine_0_picks_184_checked : nine_0_picks_184.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_192 : List (Nat × Nat) := [(441,10), (442,10), (443,10), (444,10), (445,10), (446,10), (447,10), (451,10)]
private theorem nine_0_picks_192_checked : nine_0_picks_192.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_200 : List (Nat × Nat) := [(453,10), (454,10), (455,10), (457,10), (458,10), (459,10), (460,10), (461,10)]
private theorem nine_0_picks_200_checked : nine_0_picks_200.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_208 : List (Nat × Nat) := [(462,10), (463,10), (465,10), (466,10), (467,10), (468,10), (469,10), (470,10)]
private theorem nine_0_picks_208_checked : nine_0_picks_208.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_216 : List (Nat × Nat) := [(471,10), (472,10), (473,10), (474,10), (475,10), (476,10), (477,10), (478,10)]
private theorem nine_0_picks_216_checked : nine_0_picks_216.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_224 : List (Nat × Nat) := [(479,10), (481,10), (482,10), (483,10), (484,10), (485,10), (486,10), (487,10)]
private theorem nine_0_picks_224_checked : nine_0_picks_224.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_232 : List (Nat × Nat) := [(488,10), (489,10), (490,10), (491,10), (492,10), (493,10), (494,10), (495,10)]
private theorem nine_0_picks_232_checked : nine_0_picks_232.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_240 : List (Nat × Nat) := [(496,10), (497,10), (498,10), (499,10), (500,10), (501,10), (502,10), (503,10)]
private theorem nine_0_picks_240_checked : nine_0_picks_240.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_picks_248 : List (Nat × Nat) := [(504,10), (505,10), (506,10), (507,10), (508,10), (509,10), (510,10), (511,10)]
private theorem nine_0_picks_248_checked : nine_0_picks_248.all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_0_record : NineConeRecord := ⟨nine_0_rows,nine_0_picks_0 ++ nine_0_picks_8 ++ nine_0_picks_16 ++ nine_0_picks_24 ++ nine_0_picks_32 ++ nine_0_picks_40 ++ nine_0_picks_48 ++ nine_0_picks_56 ++ nine_0_picks_64 ++ nine_0_picks_72 ++ nine_0_picks_80 ++ nine_0_picks_88 ++ nine_0_picks_96 ++ nine_0_picks_104 ++ nine_0_picks_112 ++ nine_0_picks_120 ++ nine_0_picks_128 ++ nine_0_picks_136 ++ nine_0_picks_144 ++ nine_0_picks_152 ++ nine_0_picks_160 ++ nine_0_picks_168 ++ nine_0_picks_176 ++ nine_0_picks_184 ++ nine_0_picks_192 ++ nine_0_picks_200 ++ nine_0_picks_208 ++ nine_0_picks_216 ++ nine_0_picks_224 ++ nine_0_picks_232 ++ nine_0_picks_240 ++ nine_0_picks_248⟩
private theorem nine_0_valid : (nine_0_record.rows == nineExpectedRows 0 && nineRecordCovers nine_0_record && nineRecordReplays nine_0_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_0_picks_0 ++ nine_0_picks_8 ++ nine_0_picks_16 ++ nine_0_picks_24 ++ nine_0_picks_32 ++ nine_0_picks_40 ++ nine_0_picks_48 ++ nine_0_picks_56 ++ nine_0_picks_64 ++ nine_0_picks_72 ++ nine_0_picks_80 ++ nine_0_picks_88 ++ nine_0_picks_96 ++ nine_0_picks_104 ++ nine_0_picks_112 ++ nine_0_picks_120 ++ nine_0_picks_128 ++ nine_0_picks_136 ++ nine_0_picks_144 ++ nine_0_picks_152 ++ nine_0_picks_160 ++ nine_0_picks_168 ++ nine_0_picks_176 ++ nine_0_picks_184 ++ nine_0_picks_192 ++ nine_0_picks_200 ++ nine_0_picks_208 ++ nine_0_picks_216 ++ nine_0_picks_224 ++ nine_0_picks_232 ++ nine_0_picks_240 ++ nine_0_picks_248).all (fun z => positiveTraceRejected (nineDirectRows nine_0_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_0_picks_0_checked, nine_0_picks_8_checked, nine_0_picks_16_checked, nine_0_picks_24_checked, nine_0_picks_32_checked, nine_0_picks_40_checked, nine_0_picks_48_checked, nine_0_picks_56_checked, nine_0_picks_64_checked, nine_0_picks_72_checked, nine_0_picks_80_checked, nine_0_picks_88_checked, nine_0_picks_96_checked, nine_0_picks_104_checked, nine_0_picks_112_checked, nine_0_picks_120_checked, nine_0_picks_128_checked, nine_0_picks_136_checked, nine_0_picks_144_checked, nine_0_picks_152_checked, nine_0_picks_160_checked, nine_0_picks_168_checked, nine_0_picks_176_checked, nine_0_picks_184_checked, nine_0_picks_192_checked, nine_0_picks_200_checked, nine_0_picks_208_checked, nine_0_picks_216_checked, nine_0_picks_224_checked, nine_0_picks_232_checked, nine_0_picks_240_checked, nine_0_picks_248_checked,Bool.true_and]

private def nine_block_0_items : Array NineConeRecord := #[nine_0_record]
theorem nine_block_0_1_covered : NineCovered 0 1 := by
  apply nine_covered_of_block 0 1 nine_block_0_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 1 := List.mem_range.mp hj
  interval_cases j
  · exact nine_0_valid

#print axioms nine_block_0_1_covered
end Erdos151.Order67.RankTwelveSupport
