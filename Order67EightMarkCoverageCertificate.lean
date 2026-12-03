import Order67TerminalCNF

/-!
An explicit resolution refutation for the eight-mark projection with outside adjacency masks
(0, 8, 16, 34, 36, 24), daughter counts (2, 1, 1, 2, 2, 0), and low-spoke counts
(7, 7, 7, 6, 6, 7). The 77 input clauses are a subset of its terminal coverage formula.
The accompanying Python replay verifies that every input clause comes from this profile.
-/

namespace Erdos151.Order67
open Std.Sat

def eightMarkCoverageCore : TerminalCoverageInstance where
  rowGroups := #[
    [466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476],
    [477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487],
    [493],
    [494],
    [495, 496, 497],
    [498, 499, 500],
    [501, 502],
    [503, 504],
  ]
  maskGroups := #[
    [888, 889, 890, 891, 892, 893, 894, 895, 904, 905, 906, 907, 908, 909, 910, 919, 920, 921, 922, 923, 924, 925, 933, 934, 935, 936, 995, 996, 999, 1000, 1003, 1004, 1007, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1578, 1579],
  ]
  forbidden := #[
    (466, 500),
    (467, 500),
    (468, 500),
    (469, 500),
    (470, 500),
    (471, 493),
    (472, 494),
    (473, 500),
    (475, 493),
    (476, 494),
    (477, 495),
    (478, 495),
    (479, 495),
    (480, 495),
    (481, 495),
    (482, 493),
    (483, 494),
    (484, 495),
    (486, 493),
    (487, 494),
    (493, 496),
    (493, 497),
    (493, 498),
    (493, 499),
    (493, 502),
    (493, 504),
    (474, 996),
    (474, 1000),
    (474, 1004),
    (474, 1578),
    (485, 888),
    (485, 892),
    (485, 904),
    (485, 908),
    (485, 919),
    (485, 923),
    (485, 933),
    (485, 936),
    (485, 995),
    (485, 999),
    (485, 1003),
    (485, 1007),
    (485, 1557),
    (493, 891),
    (493, 893),
    (493, 894),
    (493, 895),
    (493, 907),
    (493, 909),
    (493, 910),
    (493, 922),
    (493, 924),
    (493, 925),
    (493, 1555),
    (493, 1556),
    (493, 1558),
    (493, 1559),
    (493, 1560),
    (493, 1579),
    (495, 905),
    (495, 906),
    (495, 920),
    (495, 921),
    (495, 934),
    (495, 935),
    (495, 1554),
    (501, 890),
    (503, 889),
  ]

section
variable {active : Nat → Bool}

private theorem c0 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(466, true), (467, true), (468, true), (469, true), (470, true), (471, true), (472, true), (473, true), (474, true), (475, true), (476, true)] = true :=
  terminal_positive_clause (hCovered.1 [466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 0) (by change 0 < 8; decide)))

private theorem c1 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(477, true), (478, true), (479, true), (480, true), (481, true), (482, true), (483, true), (484, true), (485, true), (486, true), (487, true)] = true :=
  terminal_positive_clause (hCovered.1 [477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 1) (by change 1 < 8; decide)))

private theorem c2 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, true)] = true :=
  terminal_positive_clause (hCovered.1 [493] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 2) (by change 2 < 8; decide)))

private theorem c3 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(494, true)] = true :=
  terminal_positive_clause (hCovered.1 [494] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 3) (by change 3 < 8; decide)))

private theorem c4 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, true), (496, true), (497, true)] = true :=
  terminal_positive_clause (hCovered.1 [495, 496, 497] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 4) (by change 4 < 8; decide)))

private theorem c5 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(498, true), (499, true), (500, true)] = true :=
  terminal_positive_clause (hCovered.1 [498, 499, 500] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 5) (by change 5 < 8; decide)))

private theorem c6 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(501, true), (502, true)] = true :=
  terminal_positive_clause (hCovered.1 [501, 502] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 6) (by change 6 < 8; decide)))

private theorem c7 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(503, true), (504, true)] = true :=
  terminal_positive_clause (hCovered.1 [503, 504] (Array.getElem_mem (xs := eightMarkCoverageCore.rowGroups) (i := 7) (by change 7 < 8; decide)))

private theorem c8 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true), (1556, true), (1557, true), (1558, true), (1559, true), (1560, true), (1578, true), (1579, true)] = true :=
  terminal_positive_clause (hCovered.2.1 [888, 889, 890, 891, 892, 893, 894, 895, 904, 905, 906, 907, 908, 909, 910, 919, 920, 921, 922, 923, 924, 925, 933, 934, 935, 936, 995, 996, 999, 1000, 1003, 1004, 1007, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1578, 1579] (Array.getElem_mem (xs := eightMarkCoverageCore.maskGroups) (i := 0) (by change 0 < 1; decide)))

private theorem c9 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(466, false), (500, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (466, 500) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 0) (by change 0 < 68; decide)))

private theorem c10 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, false), (500, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (467, 500) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 1) (by change 1 < 68; decide)))

private theorem c11 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(468, false), (500, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (468, 500) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 2) (by change 2 < 68; decide)))

private theorem c12 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(469, false), (500, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (469, 500) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 3) (by change 3 < 68; decide)))

private theorem c13 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(470, false), (500, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (470, 500) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 4) (by change 4 < 68; decide)))

private theorem c14 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(471, false), (493, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (471, 493) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 5) (by change 5 < 68; decide)))

private theorem c15 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(472, false), (494, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (472, 494) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 6) (by change 6 < 68; decide)))

private theorem c16 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(473, false), (500, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (473, 500) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 7) (by change 7 < 68; decide)))

private theorem c17 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(475, false), (493, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (475, 493) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 8) (by change 8 < 68; decide)))

private theorem c18 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(476, false), (494, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (476, 494) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 9) (by change 9 < 68; decide)))

private theorem c19 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(477, false), (495, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (477, 495) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 10) (by change 10 < 68; decide)))

private theorem c20 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, false), (495, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (478, 495) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 11) (by change 11 < 68; decide)))

private theorem c21 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(479, false), (495, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (479, 495) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 12) (by change 12 < 68; decide)))

private theorem c22 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(480, false), (495, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (480, 495) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 13) (by change 13 < 68; decide)))

private theorem c23 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(481, false), (495, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (481, 495) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 14) (by change 14 < 68; decide)))

private theorem c24 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(482, false), (493, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (482, 493) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 15) (by change 15 < 68; decide)))

private theorem c25 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(483, false), (494, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (483, 494) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 16) (by change 16 < 68; decide)))

private theorem c26 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(484, false), (495, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (484, 495) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 17) (by change 17 < 68; decide)))

private theorem c27 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(486, false), (493, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (486, 493) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 18) (by change 18 < 68; decide)))

private theorem c28 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(487, false), (494, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (487, 494) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 19) (by change 19 < 68; decide)))

private theorem c29 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (496, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 496) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 20) (by change 20 < 68; decide)))

private theorem c30 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (497, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 497) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 21) (by change 21 < 68; decide)))

private theorem c31 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (498, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 498) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 22) (by change 22 < 68; decide)))

private theorem c32 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (499, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 499) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 23) (by change 23 < 68; decide)))

private theorem c33 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (502, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 502) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 24) (by change 24 < 68; decide)))

private theorem c34 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (504, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 504) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 25) (by change 25 < 68; decide)))

private theorem c35 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(474, false), (996, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (474, 996) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 26) (by change 26 < 68; decide)))

private theorem c36 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(474, false), (1000, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (474, 1000) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 27) (by change 27 < 68; decide)))

private theorem c37 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(474, false), (1004, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (474, 1004) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 28) (by change 28 < 68; decide)))

private theorem c38 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(474, false), (1578, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (474, 1578) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 29) (by change 29 < 68; decide)))

private theorem c39 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (888, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 888) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 30) (by change 30 < 68; decide)))

private theorem c40 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (892, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 892) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 31) (by change 31 < 68; decide)))

private theorem c41 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (904, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 904) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 32) (by change 32 < 68; decide)))

private theorem c42 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (908, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 908) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 33) (by change 33 < 68; decide)))

private theorem c43 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (919, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 919) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 34) (by change 34 < 68; decide)))

private theorem c44 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (923, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 923) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 35) (by change 35 < 68; decide)))

private theorem c45 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (933, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 933) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 36) (by change 36 < 68; decide)))

private theorem c46 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (936, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 936) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 37) (by change 37 < 68; decide)))

private theorem c47 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (995, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 995) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 38) (by change 38 < 68; decide)))

private theorem c48 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (999, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 999) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 39) (by change 39 < 68; decide)))

private theorem c49 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (1003, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 1003) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 40) (by change 40 < 68; decide)))

private theorem c50 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (1007, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 1007) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 41) (by change 41 < 68; decide)))

private theorem c51 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, false), (1557, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (485, 1557) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 42) (by change 42 < 68; decide)))

private theorem c52 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (891, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 891) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 43) (by change 43 < 68; decide)))

private theorem c53 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (893, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 893) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 44) (by change 44 < 68; decide)))

private theorem c54 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (894, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 894) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 45) (by change 45 < 68; decide)))

private theorem c55 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (895, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 895) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 46) (by change 46 < 68; decide)))

private theorem c56 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (907, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 907) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 47) (by change 47 < 68; decide)))

private theorem c57 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (909, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 909) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 48) (by change 48 < 68; decide)))

private theorem c58 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (910, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 910) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 49) (by change 49 < 68; decide)))

private theorem c59 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (922, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 922) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 50) (by change 50 < 68; decide)))

private theorem c60 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (924, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 924) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 51) (by change 51 < 68; decide)))

private theorem c61 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (925, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 925) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 52) (by change 52 < 68; decide)))

private theorem c62 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (1555, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 1555) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 53) (by change 53 < 68; decide)))

private theorem c63 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (1556, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 1556) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 54) (by change 54 < 68; decide)))

private theorem c64 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (1558, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 1558) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 55) (by change 55 < 68; decide)))

private theorem c65 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (1559, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 1559) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 56) (by change 56 < 68; decide)))

private theorem c66 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (1560, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 1560) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 57) (by change 57 < 68; decide)))

private theorem c67 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(493, false), (1579, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (493, 1579) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 58) (by change 58 < 68; decide)))

private theorem c68 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, false), (905, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (495, 905) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 59) (by change 59 < 68; decide)))

private theorem c69 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, false), (906, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (495, 906) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 60) (by change 60 < 68; decide)))

private theorem c70 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, false), (920, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (495, 920) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 61) (by change 61 < 68; decide)))

private theorem c71 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, false), (921, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (495, 921) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 62) (by change 62 < 68; decide)))

private theorem c72 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, false), (934, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (495, 934) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 63) (by change 63 < 68; decide)))

private theorem c73 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, false), (935, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (495, 935) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 64) (by change 64 < 68; decide)))

private theorem c74 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, false), (1554, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (495, 1554) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 65) (by change 65 < 68; decide)))

private theorem c75 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(501, false), (890, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (501, 890) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 66) (by change 66 < 68; decide)))

private theorem c76 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(503, false), (889, false)] = true :=
  terminal_forbidden_clause (hCovered.2.2 (503, 889) (Array.getElem_mem (xs := eightMarkCoverageCore.forbidden) (i := 67) (by change 67 < 68; decide)))

private theorem r0 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(471, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c14 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r1 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(472, false)] = true := by
  have h := terminal_resolve 494 (c3 hCovered) (c15 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r2 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(475, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c17 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r3 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(476, false)] = true := by
  have h := terminal_resolve 494 (c3 hCovered) (c18 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r4 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(482, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c24 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r5 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(483, false)] = true := by
  have h := terminal_resolve 494 (c3 hCovered) (c25 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r6 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(486, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c27 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r7 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(487, false)] = true := by
  have h := terminal_resolve 494 (c3 hCovered) (c28 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r8 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(496, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c29 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r9 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(497, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c30 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r10 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, true), (497, true)] = true := by
  have h := terminal_resolve 496 (c4 hCovered) (r8 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r11 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(495, true)] = true := by
  have h := terminal_resolve 497 (r10 hCovered) (r9 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r12 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(477, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c19 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r13 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c20 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r14 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(479, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c21 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r15 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(480, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c22 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r16 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(481, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c23 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r17 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(484, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c26 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r18 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(477, true), (478, true), (479, true), (480, true), (481, true), (482, true), (483, true), (484, true), (485, true), (486, true)] = true := by
  have h := terminal_resolve 487 (c1 hCovered) (r7 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r19 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(477, true), (478, true), (479, true), (480, true), (481, true), (482, true), (483, true), (484, true), (485, true)] = true := by
  have h := terminal_resolve 486 (r18 hCovered) (r6 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r20 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, true), (479, true), (480, true), (481, true), (482, true), (483, true), (484, true), (485, true)] = true := by
  have h := terminal_resolve 477 (r19 hCovered) (r12 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r21 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, true), (479, true), (480, true), (481, true), (482, true), (483, true), (485, true)] = true := by
  have h := terminal_resolve 484 (r20 hCovered) (r17 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r22 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, true), (479, true), (480, true), (481, true), (482, true), (485, true)] = true := by
  have h := terminal_resolve 483 (r21 hCovered) (r5 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r23 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, true), (479, true), (480, true), (481, true), (485, true)] = true := by
  have h := terminal_resolve 482 (r22 hCovered) (r4 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r24 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, true), (479, true), (480, true), (485, true)] = true := by
  have h := terminal_resolve 481 (r23 hCovered) (r16 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r25 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, true), (479, true), (485, true)] = true := by
  have h := terminal_resolve 480 (r24 hCovered) (r15 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r26 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(478, true), (485, true)] = true := by
  have h := terminal_resolve 479 (r25 hCovered) (r14 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r27 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(485, true)] = true := by
  have h := terminal_resolve 478 (r26 hCovered) (r13 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r28 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(498, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c31 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r29 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(499, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c32 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r30 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(499, true), (500, true)] = true := by
  have h := terminal_resolve 498 (c5 hCovered) (r28 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r31 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(500, true)] = true := by
  have h := terminal_resolve 499 (r30 hCovered) (r29 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r32 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(466, false)] = true := by
  have h := terminal_resolve 500 (r31 hCovered) (c9 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r33 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, false)] = true := by
  have h := terminal_resolve 500 (r31 hCovered) (c10 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r34 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(468, false)] = true := by
  have h := terminal_resolve 500 (r31 hCovered) (c11 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r35 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(469, false)] = true := by
  have h := terminal_resolve 500 (r31 hCovered) (c12 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r36 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(470, false)] = true := by
  have h := terminal_resolve 500 (r31 hCovered) (c13 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r37 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(473, false)] = true := by
  have h := terminal_resolve 500 (r31 hCovered) (c16 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r38 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(466, true), (467, true), (468, true), (469, true), (470, true), (471, true), (472, true), (473, true), (474, true), (475, true)] = true := by
  have h := terminal_resolve 476 (c0 hCovered) (r3 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r39 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(466, true), (467, true), (468, true), (469, true), (470, true), (471, true), (472, true), (473, true), (474, true)] = true := by
  have h := terminal_resolve 475 (r38 hCovered) (r2 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r40 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, true), (468, true), (469, true), (470, true), (471, true), (472, true), (473, true), (474, true)] = true := by
  have h := terminal_resolve 466 (r39 hCovered) (r32 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r41 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, true), (468, true), (469, true), (470, true), (471, true), (472, true), (474, true)] = true := by
  have h := terminal_resolve 473 (r40 hCovered) (r37 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r42 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, true), (468, true), (469, true), (470, true), (471, true), (474, true)] = true := by
  have h := terminal_resolve 472 (r41 hCovered) (r1 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r43 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, true), (468, true), (469, true), (470, true), (474, true)] = true := by
  have h := terminal_resolve 471 (r42 hCovered) (r0 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r44 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, true), (468, true), (469, true), (474, true)] = true := by
  have h := terminal_resolve 470 (r43 hCovered) (r36 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r45 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, true), (468, true), (474, true)] = true := by
  have h := terminal_resolve 469 (r44 hCovered) (r35 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r46 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(467, true), (474, true)] = true := by
  have h := terminal_resolve 468 (r45 hCovered) (r34 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r47 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(474, true)] = true := by
  have h := terminal_resolve 467 (r46 hCovered) (r33 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r48 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(502, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c33 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r49 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(501, true)] = true := by
  have h := terminal_resolve 502 (c6 hCovered) (r48 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r50 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(504, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c34 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r51 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(503, true)] = true := by
  have h := terminal_resolve 504 (c7 hCovered) (r50 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r52 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(996, false)] = true := by
  have h := terminal_resolve 474 (r47 hCovered) (c35 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r53 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1000, false)] = true := by
  have h := terminal_resolve 474 (r47 hCovered) (c36 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r54 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1004, false)] = true := by
  have h := terminal_resolve 474 (r47 hCovered) (c37 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r55 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1578, false)] = true := by
  have h := terminal_resolve 474 (r47 hCovered) (c38 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r56 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c39 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r57 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(892, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c40 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r58 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(904, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c41 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r59 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(908, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c42 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r60 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(919, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c43 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r61 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(923, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c44 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r62 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(933, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c45 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r63 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(936, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c46 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r64 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(995, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c47 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r65 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(999, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c48 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r66 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1003, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c49 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r67 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1007, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c50 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r68 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1557, false)] = true := by
  have h := terminal_resolve 485 (r27 hCovered) (c51 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r69 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(891, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c52 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r70 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(893, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c53 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r71 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(894, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c54 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r72 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(895, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c55 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r73 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(907, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c56 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r74 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(909, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c57 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r75 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(910, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c58 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r76 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(922, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c59 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r77 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(924, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c60 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r78 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(925, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c61 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r79 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1555, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c62 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r80 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1556, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c63 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r81 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1558, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c64 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r82 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1559, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c65 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r83 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1560, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c66 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r84 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1579, false)] = true := by
  have h := terminal_resolve 493 (c2 hCovered) (c67 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r85 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(905, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c68 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r86 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(906, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c69 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r87 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(920, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c70 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r88 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(921, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c71 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r89 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(934, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c72 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r90 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(935, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c73 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r91 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(1554, false)] = true := by
  have h := terminal_resolve 495 (r11 hCovered) (c74 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r92 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(890, false)] = true := by
  have h := terminal_resolve 501 (r49 hCovered) (c75 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r93 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true), (1556, true), (1557, true), (1558, true), (1559, true), (1560, true), (1578, true)] = true := by
  have h := terminal_resolve 1579 (c8 hCovered) (r84 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r94 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true), (1556, true), (1557, true), (1558, true), (1559, true), (1560, true)] = true := by
  have h := terminal_resolve 1578 (r93 hCovered) (r55 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r95 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true), (1556, true), (1557, true), (1558, true), (1559, true)] = true := by
  have h := terminal_resolve 1560 (r94 hCovered) (r83 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r96 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true), (1556, true), (1557, true), (1558, true)] = true := by
  have h := terminal_resolve 1559 (r95 hCovered) (r82 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r97 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true), (1556, true), (1557, true)] = true := by
  have h := terminal_resolve 1558 (r96 hCovered) (r81 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r98 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true), (1556, true)] = true := by
  have h := terminal_resolve 1557 (r97 hCovered) (r68 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r99 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true), (1555, true)] = true := by
  have h := terminal_resolve 1556 (r98 hCovered) (r80 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r100 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true), (1554, true)] = true := by
  have h := terminal_resolve 1555 (r99 hCovered) (r79 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r101 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true), (1007, true)] = true := by
  have h := terminal_resolve 1554 (r100 hCovered) (r91 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r102 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true), (1004, true)] = true := by
  have h := terminal_resolve 1007 (r101 hCovered) (r67 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r103 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true), (1003, true)] = true := by
  have h := terminal_resolve 1004 (r102 hCovered) (r54 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r104 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true), (1000, true)] = true := by
  have h := terminal_resolve 1003 (r103 hCovered) (r66 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r105 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true), (999, true)] = true := by
  have h := terminal_resolve 1000 (r104 hCovered) (r53 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r106 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true), (996, true)] = true := by
  have h := terminal_resolve 999 (r105 hCovered) (r65 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r107 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true), (995, true)] = true := by
  have h := terminal_resolve 996 (r106 hCovered) (r52 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r108 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true), (936, true)] = true := by
  have h := terminal_resolve 995 (r107 hCovered) (r64 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r109 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true), (935, true)] = true := by
  have h := terminal_resolve 936 (r108 hCovered) (r63 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r110 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true), (934, true)] = true := by
  have h := terminal_resolve 935 (r109 hCovered) (r90 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r111 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true), (933, true)] = true := by
  have h := terminal_resolve 934 (r110 hCovered) (r89 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r112 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true), (925, true)] = true := by
  have h := terminal_resolve 933 (r111 hCovered) (r62 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r113 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true), (924, true)] = true := by
  have h := terminal_resolve 925 (r112 hCovered) (r78 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r114 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true), (923, true)] = true := by
  have h := terminal_resolve 924 (r113 hCovered) (r77 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r115 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true), (922, true)] = true := by
  have h := terminal_resolve 923 (r114 hCovered) (r61 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r116 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true), (921, true)] = true := by
  have h := terminal_resolve 922 (r115 hCovered) (r76 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r117 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true), (920, true)] = true := by
  have h := terminal_resolve 921 (r116 hCovered) (r88 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r118 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true), (919, true)] = true := by
  have h := terminal_resolve 920 (r117 hCovered) (r87 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r119 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true), (910, true)] = true := by
  have h := terminal_resolve 919 (r118 hCovered) (r60 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r120 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true), (909, true)] = true := by
  have h := terminal_resolve 910 (r119 hCovered) (r75 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r121 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true), (908, true)] = true := by
  have h := terminal_resolve 909 (r120 hCovered) (r74 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r122 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true), (907, true)] = true := by
  have h := terminal_resolve 908 (r121 hCovered) (r59 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r123 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true), (906, true)] = true := by
  have h := terminal_resolve 907 (r122 hCovered) (r73 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r124 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true), (905, true)] = true := by
  have h := terminal_resolve 906 (r123 hCovered) (r86 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r125 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true), (904, true)] = true := by
  have h := terminal_resolve 905 (r124 hCovered) (r85 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r126 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true), (895, true)] = true := by
  have h := terminal_resolve 904 (r125 hCovered) (r58 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r127 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true), (894, true)] = true := by
  have h := terminal_resolve 895 (r126 hCovered) (r72 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r128 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true), (893, true)] = true := by
  have h := terminal_resolve 894 (r127 hCovered) (r71 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r129 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true), (892, true)] = true := by
  have h := terminal_resolve 893 (r128 hCovered) (r70 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r130 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true), (891, true)] = true := by
  have h := terminal_resolve 892 (r129 hCovered) (r57 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r131 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(888, true), (889, true), (890, true)] = true := by
  have h := terminal_resolve 891 (r130 hCovered) (r69 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r132 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(889, true), (890, true)] = true := by
  have h := terminal_resolve 888 (r131 hCovered) (r56 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r133 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(889, true)] = true := by
  have h := terminal_resolve 890 (r132 hCovered) (r92 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r134 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [(503, false)] = true := by
  have h := terminal_resolve 889 (r133 hCovered) (c76 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

private theorem r135 (hCovered : eightMarkCoverageCore.covered active) :
    CNF.Clause.eval active [] = true := by
  have h := terminal_resolve 503 (r51 hCovered) (r134 hCovered) (by decide +kernel) (by decide +kernel)
  exact h

theorem eight_mark_coverage_core_excluded :
    ¬ ∃ a, eightMarkCoverageCore.covered a := by
  rintro ⟨a, hCovered⟩
  have impossible := r135 hCovered
  simp at impossible

end
end Erdos151.Order67
