import order67_lean.master.Validity124

/-! Checked branch trees for catalogue batch 12. -/
namespace Erdos151.Order67.Master.Price124
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

open private run_ok from order67_lean.master.Validity124

private def Covered (g : Group) (ms : List Nat) : Prop :=
  ∀ m ∈ ms, good g m = true → ∃ t, test g m (base g m) (ceil g m) t = true

private theorem join {g : Group} {l r : List Nat} (a : Covered g l) (b : Covered g r) :
    Covered g (l ++ r) := by
  intro m h
  exact (List.mem_append.mp h).elim (a m) (b m)

private theorem extend {g : Group} {l : List Group} (h : Valid g)
    (a : ∀ m ∈ l, Valid m) : ∀ m ∈ g :: l, Valid m := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl|hm
  · exact h
  exact a _ hm

private def g0 : Group := batch12.getD 0 ⟨[],[],[]⟩
private def forest0_0 : List Tree := [.leaf, .leaf]
private theorem p0_0 : Covered g0 g0.masks :=
  run_ok g0 g0.masks forest0_0 (by decide +kernel)
private theorem row0 : Valid g0 := p0_0

private def g1 : Group := batch12.getD 1 ⟨[],[],[]⟩
private def forest1_0 : List Tree := [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p1_0 : Covered g1 g1.masks :=
  run_ok g1 g1.masks forest1_0 (by decide +kernel)
private theorem row1 : Valid g1 := p1_0

private def g2 : Group := batch12.getD 2 ⟨[],[],[]⟩
private def forest2_0 : List Tree := []
private theorem p2_0 : Covered g2 g2.masks :=
  run_ok g2 g2.masks forest2_0 (by decide +kernel)
private theorem row2 : Valid g2 := p2_0

private def g3 : Group := batch12.getD 3 ⟨[],[],[]⟩
private def forest3_0 : List Tree := [(.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 0 3 .leaf .leaf) (.fork 2 3 .leaf .leaf))) (.fork 2 1 (.fork 1 1 (.fork 0 3 .leaf .leaf) (.fork 3 3 .leaf .leaf)) (.fork 3 3 .leaf .leaf))) (.fork 3 1 (.fork 2 1 (.fork 1 1 (.fork 0 3 .leaf .leaf) (.fork 4 3 .leaf .leaf)) (.fork 4 3 .leaf .leaf)) (.fork 4 3 .leaf .leaf))), (.fork 5 1 (.fork 4 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 3 3 .leaf .leaf))) (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 4 3 .leaf .leaf)) (.fork 4 3 .leaf .leaf))) (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 5 3 .leaf .leaf)) (.fork 5 3 .leaf .leaf)) (.fork 5 3 .leaf .leaf))), .leaf, (.fork 6 1 (.fork 4 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 3 3 .leaf .leaf))) (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 4 3 .leaf .leaf)) (.fork 4 3 .leaf .leaf))) (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 6 3 .leaf .leaf)) (.fork 6 3 .leaf .leaf)) (.fork 6 3 .leaf .leaf))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 (.fork 4 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 3 3 .leaf .leaf))) (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 4 3 .leaf .leaf)) (.fork 4 3 .leaf .leaf))) (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 8 3 .leaf .leaf)) (.fork 8 3 .leaf .leaf)) (.fork 8 3 .leaf .leaf))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p3_0 : Covered g3 [31, 62, 63, 94, 95, 126, 127, 159, 175, 190, 191, 222, 223, 235, 239, 250, 251, 254, 255, 286, 287, 318, 319, 350, 351, 382, 383, 407, 414, 415, 423, 431, 439, 446, 447, 469, 471, 476, 477, 478, 479] :=
  run_ok g3 [31, 62, 63, 94, 95, 126, 127, 159, 175, 190, 191, 222, 223, 235, 239, 250, 251, 254, 255, 286, 287, 318, 319, 350, 351, 382, 383, 407, 414, 415, 423, 431, 439, 446, 447, 469, 471, 476, 477, 478, 479] forest3_0 (by decide +kernel)
private def forest3_1 : List Tree := [(.fork 7 1 (.fork 8 1 (.fork 6 1 (.fork 5 3 .leaf .leaf) (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf)))) (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf))) (.fork 5 1 (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 0 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf))))) (.fork 8 1 (.fork 6 1 (.fork 5 3 .leaf .leaf) (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 6 3 .leaf .leaf) (.fork 7 2 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf)))) (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 7 2 (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf))) (.fork 5 1 (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 7 2 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf)) (.fork 0 1 (.fork 7 2 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf) .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p3_1 : Covered g3 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok g3 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] forest3_1 (by decide +kernel)
private theorem row3 : Valid g3 := (join p3_0 p3_1)

private def g4 : Group := batch12.getD 4 ⟨[],[],[]⟩
private def forest4_0 : List Tree := []
private theorem p4_0 : Covered g4 g4.masks :=
  run_ok g4 g4.masks forest4_0 (by decide +kernel)
private theorem row4 : Valid g4 := p4_0

private def g5 : Group := batch12.getD 5 ⟨[],[],[]⟩
private def forest5_0 : List Tree := []
private theorem p5_0 : Covered g5 g5.masks :=
  run_ok g5 g5.masks forest5_0 (by decide +kernel)
private theorem row5 : Valid g5 := p5_0

private def g6 : Group := batch12.getD 6 ⟨[],[],[]⟩
private def forest6_0 : List Tree := [(.fork 7 1 .leaf (.fork 5 1 .leaf (.fork 1 1 .leaf (.fork 0 1 (.fork 2 1 (.fork 5 3 .leaf .leaf) (.fork 7 2 (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p6_0 : Covered g6 g6.masks :=
  run_ok g6 g6.masks forest6_0 (by decide +kernel)
private theorem row6 : Valid g6 := p6_0

private def g7 : Group := batch12.getD 7 ⟨[],[],[]⟩
private def forest7_0 : List Tree := [(.fork 7 1 .leaf (.fork 1 1 .leaf (.fork 0 1 .leaf (.fork 5 1 (.fork 3 1 (.fork 1 2 .leaf .leaf) (.fork 7 2 (.fork 3 2 (.fork 1 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p7_0 : Covered g7 g7.masks :=
  run_ok g7 g7.masks forest7_0 (by decide +kernel)
private theorem row7 : Valid g7 := p7_0

private def g8 : Group := batch12.getD 8 ⟨[],[],[]⟩
private def forest8_0 : List Tree := []
private theorem p8_0 : Covered g8 g8.masks :=
  run_ok g8 g8.masks forest8_0 (by decide +kernel)
private theorem row8 : Valid g8 := p8_0

private def g9 : Group := batch12.getD 9 ⟨[],[],[]⟩
private def forest9_0 : List Tree := []
private theorem p9_0 : Covered g9 g9.masks :=
  run_ok g9 g9.masks forest9_0 (by decide +kernel)
private theorem row9 : Valid g9 := p9_0

private def g10 : Group := batch12.getD 10 ⟨[],[],[]⟩
private def forest10_0 : List Tree := []
private theorem p10_0 : Covered g10 g10.masks :=
  run_ok g10 g10.masks forest10_0 (by decide +kernel)
private theorem row10 : Valid g10 := p10_0

private def g11 : Group := batch12.getD 11 ⟨[],[],[]⟩
private def forest11_0 : List Tree := []
private theorem p11_0 : Covered g11 g11.masks :=
  run_ok g11 g11.masks forest11_0 (by decide +kernel)
private theorem row11 : Valid g11 := p11_0

private def g12 : Group := batch12.getD 12 ⟨[],[],[]⟩
private def forest12_0 : List Tree := []
private theorem p12_0 : Covered g12 g12.masks :=
  run_ok g12 g12.masks forest12_0 (by decide +kernel)
private theorem row12 : Valid g12 := p12_0

private def g13 : Group := batch12.getD 13 ⟨[],[],[]⟩
private def forest13_0 : List Tree := []
private theorem p13_0 : Covered g13 g13.masks :=
  run_ok g13 g13.masks forest13_0 (by decide +kernel)
private theorem row13 : Valid g13 := p13_0

private def g14 : Group := batch12.getD 14 ⟨[],[],[]⟩
private def forest14_0 : List Tree := []
private theorem p14_0 : Covered g14 g14.masks :=
  run_ok g14 g14.masks forest14_0 (by decide +kernel)
private theorem row14 : Valid g14 := p14_0

private def g15 : Group := batch12.getD 15 ⟨[],[],[]⟩
private def forest15_0 : List Tree := [(.fork 7 1 .leaf (.fork 5 1 .leaf (.fork 3 1 .leaf (.fork 6 1 (.fork 4 1 (.fork 5 3 .leaf .leaf) (.fork 7 2 (.fork 5 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p15_0 : Covered g15 g15.masks :=
  run_ok g15 g15.masks forest15_0 (by decide +kernel)
private theorem row15 : Valid g15 := p15_0

private def g16 : Group := batch12.getD 16 ⟨[],[],[]⟩
private def forest16_0 : List Tree := [(.fork 7 1 .leaf (.fork 6 1 .leaf (.fork 3 1 .leaf (.fork 5 1 (.fork 1 1 (.fork 6 3 .leaf .leaf) (.fork 7 2 (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p16_0 : Covered g16 g16.masks :=
  run_ok g16 g16.masks forest16_0 (by decide +kernel)
private theorem row16 : Valid g16 := p16_0

private def g17 : Group := batch12.getD 17 ⟨[],[],[]⟩
private def forest17_0 : List Tree := [(.fork 7 1 .leaf (.fork 8 1 .leaf (.fork 2 1 .leaf (.fork 0 1 (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 7 2 (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p17_0 : Covered g17 g17.masks :=
  run_ok g17 g17.masks forest17_0 (by decide +kernel)
private theorem row17 : Valid g17 := p17_0

private def g18 : Group := batch12.getD 18 ⟨[],[],[]⟩
private def forest18_0 : List Tree := [(.fork 7 1 .leaf (.fork 2 1 .leaf (.fork 0 1 .leaf (.fork 8 1 (.fork 4 1 (.fork 2 2 .leaf .leaf) (.fork 7 2 (.fork 4 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p18_0 : Covered g18 g18.masks :=
  run_ok g18 g18.masks forest18_0 (by decide +kernel)
private theorem row18 : Valid g18 := p18_0

private def g19 : Group := batch12.getD 19 ⟨[],[],[]⟩
private def forest19_0 : List Tree := []
private theorem p19_0 : Covered g19 g19.masks :=
  run_ok g19 g19.masks forest19_0 (by decide +kernel)
private theorem row19 : Valid g19 := p19_0

private def g20 : Group := batch12.getD 20 ⟨[],[],[]⟩
private def forest20_0 : List Tree := []
private theorem p20_0 : Covered g20 g20.masks :=
  run_ok g20 g20.masks forest20_0 (by decide +kernel)
private theorem row20 : Valid g20 := p20_0

private def g21 : Group := batch12.getD 21 ⟨[],[],[]⟩
private def forest21_0 : List Tree := []
private theorem p21_0 : Covered g21 g21.masks :=
  run_ok g21 g21.masks forest21_0 (by decide +kernel)
private theorem row21 : Valid g21 := p21_0

private def g22 : Group := batch12.getD 22 ⟨[],[],[]⟩
private def forest22_0 : List Tree := []
private theorem p22_0 : Covered g22 g22.masks :=
  run_ok g22 g22.masks forest22_0 (by decide +kernel)
private theorem row22 : Valid g22 := p22_0

private def g23 : Group := batch12.getD 23 ⟨[],[],[]⟩
private def forest23_0 : List Tree := [(.fork 7 1 .leaf (.fork 8 1 .leaf (.fork 4 1 .leaf (.fork 6 1 (.fork 3 1 (.fork 8 3 .leaf .leaf) (.fork 7 2 (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p23_0 : Covered g23 g23.masks :=
  run_ok g23 g23.masks forest23_0 (by decide +kernel)
private theorem row23 : Valid g23 := p23_0

private def g24 : Group := batch12.getD 24 ⟨[],[],[]⟩
private def forest24_0 : List Tree := [(.fork 7 1 .leaf (.fork 6 1 .leaf (.fork 4 1 .leaf (.fork 8 1 (.fork 2 1 (.fork 6 3 .leaf .leaf) (.fork 7 2 (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf)) .leaf)))), .leaf, .leaf, .leaf]
private theorem p24_0 : Covered g24 g24.masks :=
  run_ok g24 g24.masks forest24_0 (by decide +kernel)
private theorem row24 : Valid g24 := p24_0

private def g25 : Group := batch12.getD 25 ⟨[],[],[]⟩
private def forest25_0 : List Tree := []
private theorem p25_0 : Covered g25 g25.masks :=
  run_ok g25 g25.masks forest25_0 (by decide +kernel)
private theorem row25 : Valid g25 := p25_0

private def g26 : Group := batch12.getD 26 ⟨[],[],[]⟩
private def forest26_0 : List Tree := [.leaf, .leaf]
private theorem p26_0 : Covered g26 g26.masks :=
  run_ok g26 g26.masks forest26_0 (by decide +kernel)
private theorem row26 : Valid g26 := p26_0

private def g27 : Group := batch12.getD 27 ⟨[],[],[]⟩
private def forest27_0 : List Tree := [(.fork 5 1 (.fork 3 1 (.fork 2 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 2 3 .leaf .leaf) (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 3 2 (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf))))) (.fork 3 1 (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 5 2 (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 5 2 (.fork 3 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 5 2 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf) .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p27_0 : Covered g27 [47, 63, 111, 126, 127, 175, 191, 235, 239, 250, 251, 254, 255, 287, 303, 319] :=
  run_ok g27 [47, 63, 111, 126, 127, 175, 191, 235, 239, 250, 251, 254, 255, 287, 303, 319] forest27_0 (by decide +kernel)
private def forest27_1 : List Tree := [(.fork 8 1 (.fork 6 1 (.fork 4 1 (.fork 3 3 .leaf .leaf) (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 4 3 .leaf .leaf) (.fork 4 2 (.fork 3 3 .leaf .leaf) .leaf)))) (.fork 4 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf))) (.fork 3 1 (.fork 2 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf)) (.fork 2 1 (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf) (.fork 6 2 (.fork 4 2 (.fork 3 3 .leaf .leaf) .leaf) .leaf))))) (.fork 6 1 (.fork 4 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 3 3 .leaf .leaf) .leaf))) (.fork 3 1 (.fork 2 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf)) (.fork 2 1 (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 4 2 (.fork 3 3 .leaf .leaf) .leaf) .leaf)))) (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 2 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf) .leaf))) (.fork 3 1 (.fork 2 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf)) (.fork 2 1 (.fork 8 2 (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf) .leaf))))), .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf]
private theorem p27_1 : Covered g27 [348, 349, 350, 351, 365, 367, 380, 381, 382, 383, 407, 415, 423, 431, 439, 447, 469, 471, 476, 477, 478, 479] :=
  run_ok g27 [348, 349, 350, 351, 365, 367, 380, 381, 382, 383, 407, 415, 423, 431, 439, 447, 469, 471, 476, 477, 478, 479] forest27_1 (by decide +kernel)
private def forest27_2 : List Tree := [(.fork 8 1 (.fork 7 1 (.fork 6 1 (.fork 5 3 .leaf .leaf) (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf)))) (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 7 3 .leaf .leaf) (.fork 7 2 (.fork 5 3 .leaf .leaf) .leaf))) (.fork 5 1 (.fork 0 1 (.fork 7 3 .leaf .leaf) (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 0 1 (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 7 2 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf))))) (.fork 7 1 (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf))) (.fork 5 1 (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 0 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf)))) (.fork 6 1 (.fork 5 1 (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf)) (.fork 0 1 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 7 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf))) (.fork 5 1 (.fork 0 1 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf)) (.fork 0 1 (.fork 8 2 (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf) .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, (.fork 8 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, (.fork 8 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf]
private theorem p27_2 : Covered g27 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok g27 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] forest27_2 (by decide +kernel)
private theorem row27 : Valid g27 := (join (join p27_0 p27_1) p27_2)

private def g28 : Group := batch12.getD 28 ⟨[],[],[]⟩
private def forest28_0 : List Tree := [.leaf, .leaf]
private theorem p28_0 : Covered g28 g28.masks :=
  run_ok g28 g28.masks forest28_0 (by decide +kernel)
private theorem row28 : Valid g28 := p28_0

private def g29 : Group := batch12.getD 29 ⟨[],[],[]⟩
private def forest29_0 : List Tree := [.leaf, .leaf]
private theorem p29_0 : Covered g29 g29.masks :=
  run_ok g29 g29.masks forest29_0 (by decide +kernel)
private theorem row29 : Valid g29 := p29_0

private def g30 : Group := batch12.getD 30 ⟨[],[],[]⟩
private def forest30_0 : List Tree := [.leaf, .leaf]
private theorem p30_0 : Covered g30 g30.masks :=
  run_ok g30 g30.masks forest30_0 (by decide +kernel)
private theorem row30 : Valid g30 := p30_0

private def g31 : Group := batch12.getD 31 ⟨[],[],[]⟩
private def forest31_0 : List Tree := [.leaf, .leaf]
private theorem p31_0 : Covered g31 g31.masks :=
  run_ok g31 g31.masks forest31_0 (by decide +kernel)
private theorem row31 : Valid g31 := p31_0

private def g32 : Group := batch12.getD 32 ⟨[],[],[]⟩
private def forest32_0 : List Tree := [.leaf, .leaf]
private theorem p32_0 : Covered g32 g32.masks :=
  run_ok g32 g32.masks forest32_0 (by decide +kernel)
private theorem row32 : Valid g32 := p32_0

private def g33 : Group := batch12.getD 33 ⟨[],[],[]⟩
private def forest33_0 : List Tree := [.leaf, .leaf]
private theorem p33_0 : Covered g33 g33.masks :=
  run_ok g33 g33.masks forest33_0 (by decide +kernel)
private theorem row33 : Valid g33 := p33_0

private def g34 : Group := batch12.getD 34 ⟨[],[],[]⟩
private def forest34_0 : List Tree := [.leaf, .leaf]
private theorem p34_0 : Covered g34 g34.masks :=
  run_ok g34 g34.masks forest34_0 (by decide +kernel)
private theorem row34 : Valid g34 := p34_0

private def g35 : Group := batch12.getD 35 ⟨[],[],[]⟩
private def forest35_0 : List Tree := [(.fork 5 1 (.fork 3 1 (.fork 2 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 2 3 .leaf .leaf) (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 3 2 (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf))))) (.fork 3 1 (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 5 2 (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 5 2 (.fork 3 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 5 2 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf) .leaf))))), .leaf, .leaf, .leaf, (.fork 6 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, (.fork 5 1 .leaf (.fork 3 1 .leaf .leaf)), .leaf, (.fork 6 1 .leaf (.fork 3 1 .leaf .leaf)), .leaf, (.fork 6 1 .leaf (.fork 3 1 .leaf .leaf)), (.fork 6 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 5 1 .leaf .leaf))]
private theorem p35_0 : Covered g35 [47, 63, 111, 126, 127, 175, 191, 235, 239, 250, 251, 254, 255, 287, 303, 319] :=
  run_ok g35 [47, 63, 111, 126, 127, 175, 191, 235, 239, 250, 251, 254, 255, 287, 303, 319] forest35_0 (by decide +kernel)
private def forest35_1 : List Tree := [(.fork 8 1 (.fork 6 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf)))) (.fork 3 1 (.fork 2 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf))) (.fork 2 1 (.fork 4 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 4 1 (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 6 2 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf))))) (.fork 6 1 (.fork 3 1 (.fork 2 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf))) (.fork 2 1 (.fork 4 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 4 1 (.fork 8 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)))) (.fork 3 1 (.fork 2 1 (.fork 4 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 4 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf))) (.fork 2 1 (.fork 4 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf) .leaf)) (.fork 4 1 (.fork 8 2 (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf) .leaf) .leaf))))), .leaf, .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, (.fork 8 1 .leaf (.fork 3 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 5 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, (.fork 6 1 .leaf (.fork 2 1 .leaf .leaf)), .leaf, (.fork 6 1 .leaf (.fork 3 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf]
private theorem p35_1 : Covered g35 [348, 349, 350, 351, 365, 367, 380, 381, 382, 383, 407, 415, 423, 431, 439, 447, 469, 471, 476, 477, 478, 479] :=
  run_ok g35 [348, 349, 350, 351, 365, 367, 380, 381, 382, 383, 407, 415, 423, 431, 439, 447, 469, 471, 476, 477, 478, 479] forest35_1 (by decide +kernel)
private def forest35_2 : List Tree := [(.fork 8 1 (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf)))) (.fork 5 1 (.fork 0 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf)) (.fork 7 1 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) (.fork 6 2 (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf))))) (.fork 6 1 (.fork 5 1 (.fork 0 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf)) (.fork 7 1 (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf)))) (.fork 5 1 (.fork 0 1 (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 7 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 0 3 .leaf .leaf) .leaf) .leaf))) (.fork 0 1 (.fork 7 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf)) (.fork 7 1 (.fork 8 2 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) .leaf) .leaf))))), .leaf, .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 6 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, (.fork 8 1 .leaf (.fork 5 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf]
private theorem p35_2 : Covered g35 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok g35 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] forest35_2 (by decide +kernel)
private theorem row35 : Valid g35 := (join (join p35_0 p35_1) p35_2)

theorem cover12 : ∀ g ∈ batch12, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (extend row22 (extend row23 (extend row24 (extend row25 (extend row26 (extend row27 (extend row28 (extend row29 (extend row30 (extend row31 (extend row32 (extend row33 (extend row34 (extend row35 (show ∀ m ∈ ([] : List Group), Valid m from by simp)))))))))))))))))))))))))))))))))))))

end Erdos151.Order67.Master.Price124
