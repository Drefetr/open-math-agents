import order67_lean.master.Validity124

/-! Checked branch trees for catalogue batch 9. -/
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

private def g0 : Group := batch9.getD 0 ⟨[],[],[]⟩
private def forest0_0 : List Tree := [.leaf, .leaf]
private theorem p0_0 : Covered g0 g0.masks :=
  run_ok g0 g0.masks forest0_0 (by decide +kernel)
private theorem row0 : Valid g0 := p0_0

private def g1 : Group := batch9.getD 1 ⟨[],[],[]⟩
private def forest1_0 : List Tree := []
private theorem p1_0 : Covered g1 g1.masks :=
  run_ok g1 g1.masks forest1_0 (by decide +kernel)
private theorem row1 : Valid g1 := p1_0

private def g2 : Group := batch9.getD 2 ⟨[],[],[]⟩
private def forest2_0 : List Tree := []
private theorem p2_0 : Covered g2 g2.masks :=
  run_ok g2 g2.masks forest2_0 (by decide +kernel)
private theorem row2 : Valid g2 := p2_0

private def g3 : Group := batch9.getD 3 ⟨[],[],[]⟩
private def forest3_0 : List Tree := [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p3_0 : Covered g3 g3.masks :=
  run_ok g3 g3.masks forest3_0 (by decide +kernel)
private theorem row3 : Valid g3 := p3_0

private def g4 : Group := batch9.getD 4 ⟨[],[],[]⟩
private def forest4_0 : List Tree := []
private theorem p4_0 : Covered g4 g4.masks :=
  run_ok g4 g4.masks forest4_0 (by decide +kernel)
private theorem row4 : Valid g4 := p4_0

private def g5 : Group := batch9.getD 5 ⟨[],[],[]⟩
private def forest5_0 : List Tree := [.leaf]
private theorem p5_0 : Covered g5 g5.masks :=
  run_ok g5 g5.masks forest5_0 (by decide +kernel)
private theorem row5 : Valid g5 := p5_0

private def g6 : Group := batch9.getD 6 ⟨[],[],[]⟩
private def forest6_0 : List Tree := []
private theorem p6_0 : Covered g6 g6.masks :=
  run_ok g6 g6.masks forest6_0 (by decide +kernel)
private theorem row6 : Valid g6 := p6_0

private def g7 : Group := batch9.getD 7 ⟨[],[],[]⟩
private def forest7_0 : List Tree := [.leaf]
private theorem p7_0 : Covered g7 g7.masks :=
  run_ok g7 g7.masks forest7_0 (by decide +kernel)
private theorem row7 : Valid g7 := p7_0

private def g8 : Group := batch9.getD 8 ⟨[],[],[]⟩
private def forest8_0 : List Tree := [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p8_0 : Covered g8 g8.masks :=
  run_ok g8 g8.masks forest8_0 (by decide +kernel)
private theorem row8 : Valid g8 := p8_0

private def g9 : Group := batch9.getD 9 ⟨[],[],[]⟩
private def forest9_0 : List Tree := [.leaf, .leaf]
private theorem p9_0 : Covered g9 g9.masks :=
  run_ok g9 g9.masks forest9_0 (by decide +kernel)
private theorem row9 : Valid g9 := p9_0

private def g10 : Group := batch9.getD 10 ⟨[],[],[]⟩
private def forest10_0 : List Tree := []
private theorem p10_0 : Covered g10 g10.masks :=
  run_ok g10 g10.masks forest10_0 (by decide +kernel)
private theorem row10 : Valid g10 := p10_0

private def g11 : Group := batch9.getD 11 ⟨[],[],[]⟩
private def forest11_0 : List Tree := []
private theorem p11_0 : Covered g11 g11.masks :=
  run_ok g11 g11.masks forest11_0 (by decide +kernel)
private theorem row11 : Valid g11 := p11_0

private def g12 : Group := batch9.getD 12 ⟨[],[],[]⟩
private def forest12_0 : List Tree := [(.fork 5 1 (.fork 0 1 (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf)))) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 6 2 .leaf .leaf) (.fork 0 2 (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 6 3 .leaf .leaf) (.fork 5 2 (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)))) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 2 2 .leaf .leaf))))), .leaf, (.fork 5 1 (.fork 0 1 (.fork 6 1 (.fork 4 3 .leaf .leaf) (.fork 4 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf)))) (.fork 6 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 6 2 .leaf .leaf) (.fork 0 2 (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 6 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 6 3 .leaf .leaf) (.fork 5 2 (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf)))) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 4 1 (.fork 2 2 .leaf .leaf) (.fork 6 2 .leaf .leaf))))), .leaf, .leaf, .leaf, (.fork 5 1 (.fork 0 1 (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 7 3 .leaf .leaf) (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf)))) (.fork 7 1 (.fork 6 2 .leaf .leaf) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 7 3 .leaf .leaf) (.fork 0 2 (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 7 3 .leaf .leaf) (.fork 5 2 (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf)))) (.fork 7 1 (.fork 6 2 .leaf .leaf) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 7 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p12_0 : Covered g12 [103, 111, 117, 119, 125, 127, 229, 231, 237, 239, 245, 247, 253, 255] :=
  run_ok g12 [103, 111, 117, 119, 125, 127, 229, 231, 237, 239, 245, 247, 253, 255] forest12_0 (by decide +kernel)
private def forest12_1 : List Tree := [(.fork 5 1 (.fork 0 1 (.fork 8 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf)))) (.fork 8 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 0 2 (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 8 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 8 2 .leaf .leaf) (.fork 5 2 (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)))) (.fork 8 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 8 2 .leaf .leaf))))), .leaf, (.fork 5 1 (.fork 0 1 (.fork 8 1 (.fork 4 3 .leaf .leaf) (.fork 4 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf)))) (.fork 8 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 0 2 (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 8 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 8 2 .leaf .leaf) (.fork 5 2 (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf)))) (.fork 8 1 (.fork 1 2 .leaf .leaf) (.fork 4 1 (.fork 1 2 .leaf .leaf) (.fork 8 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, (.fork 5 1 (.fork 0 1 (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf)))) (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 0 2 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 8 2 .leaf .leaf) (.fork 5 2 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) .leaf)))) (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 1 2 .leaf .leaf) (.fork 8 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p12_1 : Covered g12 [295, 303, 307, 311, 315, 319, 359, 367, 371, 373, 375, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447] :=
  run_ok g12 [295, 303, 307, 311, 315, 319, 359, 367, 371, 373, 375, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447] forest12_1 (by decide +kernel)
private def forest12_2 : List Tree := [(.fork 5 1 (.fork 0 1 (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf)))) (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 6 2 .leaf .leaf) (.fork 6 1 (.fork 8 3 .leaf .leaf) (.fork 0 2 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 1 (.fork 8 2 .leaf .leaf) (.fork 5 2 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) .leaf)))) (.fork 8 1 (.fork 7 3 .leaf .leaf) (.fork 7 1 (.fork 6 2 .leaf .leaf) (.fork 7 3 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p12_2 : Covered g12 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok g12 [481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] forest12_2 (by decide +kernel)
private theorem row12 : Valid g12 := (join (join p12_0 p12_1) p12_2)

private def g13 : Group := batch9.getD 13 ⟨[],[],[]⟩
private def forest13_0 : List Tree := []
private theorem p13_0 : Covered g13 g13.masks :=
  run_ok g13 g13.masks forest13_0 (by decide +kernel)
private theorem row13 : Valid g13 := p13_0

private def g14 : Group := batch9.getD 14 ⟨[],[],[]⟩
private def forest14_0 : List Tree := [.leaf, .leaf, .leaf, .leaf]
private theorem p14_0 : Covered g14 g14.masks :=
  run_ok g14 g14.masks forest14_0 (by decide +kernel)
private theorem row14 : Valid g14 := p14_0

private def g15 : Group := batch9.getD 15 ⟨[],[],[]⟩
private def forest15_0 : List Tree := []
private theorem p15_0 : Covered g15 g15.masks :=
  run_ok g15 g15.masks forest15_0 (by decide +kernel)
private theorem row15 : Valid g15 := p15_0

private def g16 : Group := batch9.getD 16 ⟨[],[],[]⟩
private def forest16_0 : List Tree := []
private theorem p16_0 : Covered g16 g16.masks :=
  run_ok g16 g16.masks forest16_0 (by decide +kernel)
private theorem row16 : Valid g16 := p16_0

private def g17 : Group := batch9.getD 17 ⟨[],[],[]⟩
private def forest17_0 : List Tree := []
private theorem p17_0 : Covered g17 g17.masks :=
  run_ok g17 g17.masks forest17_0 (by decide +kernel)
private theorem row17 : Valid g17 := p17_0

private def g18 : Group := batch9.getD 18 ⟨[],[],[]⟩
private def forest18_0 : List Tree := [.leaf, .leaf]
private theorem p18_0 : Covered g18 g18.masks :=
  run_ok g18 g18.masks forest18_0 (by decide +kernel)
private theorem row18 : Valid g18 := p18_0

private def g19 : Group := batch9.getD 19 ⟨[],[],[]⟩
private def forest19_0 : List Tree := [(.fork 6 2 .leaf .leaf), (.fork 5 1 (.fork 0 1 (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf)))) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 6 2 .leaf .leaf) (.fork 0 2 (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 6 3 .leaf .leaf) (.fork 5 2 (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)))) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 2 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 (.fork 0 1 (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf)))) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 6 2 .leaf .leaf) (.fork 0 2 (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 6 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 5 2 (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)))) (.fork 6 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 7 2 .leaf .leaf) (.fork 6 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 2 .leaf .leaf), (.fork 5 1 (.fork 0 1 (.fork 8 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf)))) (.fork 8 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 8 3 .leaf .leaf) (.fork 0 2 (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 8 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 8 2 .leaf .leaf) (.fork 5 2 (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf) .leaf)))) (.fork 8 1 (.fork 2 2 .leaf .leaf) (.fork 2 1 (.fork 1 2 .leaf .leaf) (.fork 8 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, .leaf]
private theorem p19_0 : Covered g19 [101, 103, 109, 111, 117, 119, 125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 291, 295, 299, 303, 307, 311, 315, 319, 355, 357, 359, 363, 365, 367, 371, 373, 375, 379, 381, 383] :=
  run_ok g19 [101, 103, 109, 111, 117, 119, 125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 291, 295, 299, 303, 307, 311, 315, 319, 355, 357, 359, 363, 365, 367, 371, 373, 375, 379, 381, 383] forest19_0 (by decide +kernel)
private def forest19_1 : List Tree := [(.fork 5 1 (.fork 0 1 (.fork 8 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 1 3 .leaf .leaf) .leaf)))) (.fork 8 1 (.fork 1 3 .leaf .leaf) (.fork 1 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 0 2 (.fork 8 2 (.fork 1 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 8 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 2 .leaf .leaf) (.fork 5 2 (.fork 8 2 (.fork 1 3 .leaf .leaf) .leaf) .leaf)))) (.fork 8 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 7 2 .leaf .leaf) (.fork 8 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 (.fork 0 1 (.fork 8 1 (.fork 6 3 .leaf .leaf) (.fork 6 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)))) (.fork 8 1 (.fork 6 2 .leaf .leaf) (.fork 6 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 0 2 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf))))) (.fork 0 1 (.fork 8 1 (.fork 6 3 .leaf .leaf) (.fork 6 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 2 .leaf .leaf) (.fork 5 2 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf)))) (.fork 8 1 (.fork 6 2 .leaf .leaf) (.fork 6 1 (.fork 7 2 .leaf .leaf) (.fork 8 2 .leaf .leaf))))), .leaf, .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]
private theorem p19_1 : Covered g19 [419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok g19 [419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] forest19_1 (by decide +kernel)
private theorem row19 : Valid g19 := (join p19_0 p19_1)

private def g20 : Group := batch9.getD 20 ⟨[],[],[]⟩
private def forest20_0 : List Tree := [.leaf]
private theorem p20_0 : Covered g20 g20.masks :=
  run_ok g20 g20.masks forest20_0 (by decide +kernel)
private theorem row20 : Valid g20 := p20_0

private def g21 : Group := batch9.getD 21 ⟨[],[],[]⟩
private def forest21_0 : List Tree := [.leaf]
private theorem p21_0 : Covered g21 g21.masks :=
  run_ok g21 g21.masks forest21_0 (by decide +kernel)
private theorem row21 : Valid g21 := p21_0

private def g22 : Group := batch9.getD 22 ⟨[],[],[]⟩
private def forest22_0 : List Tree := [.leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, .leaf]
private theorem p22_0 : Covered g22 g22.masks :=
  run_ok g22 g22.masks forest22_0 (by decide +kernel)
private theorem row22 : Valid g22 := p22_0

theorem cover9 : ∀ g ∈ batch9, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (extend row22 (show ∀ m ∈ ([] : List Group), Valid m from by simp))))))))))))))))))))))))

end Erdos151.Order67.Master.Price124
