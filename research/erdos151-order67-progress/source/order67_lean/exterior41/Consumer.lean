import order67_lean.exterior41.Exterior41

/-! Separate type and integration smoke tests, including both forms
of the entry premise and the individual witness interface. -/

namespace Erdos151.Order67.Exterior41
open Reduction

variable {G Q : Host} {Y : Set67} {rows : Catalogue}

example (h4 : K4Free G) (cap : Cap G) (h : 26 ≤ highCount G)
    (floor : WitnessCore.OrderFloor G 21) (w : Witness G Q) (n : WitnessCore.order Q ≤ 26) :
    ∃ Y, (∀ y, Y y → ¬ WitnessCore.support Q y) ∧ count Y = 41 ∧
      count (lowIn G Y) ≤ 15 ∧ Colourable (WitnessCore.inherited G Y) :=
  exterior15 h4 cap h (fun R wr => Nat.le_trans (by decide : 16 ≤ 21) (floor R wr)) w n

example (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → ¬ WitnessCore.support Q y) (v : V) :
    clipped G Q Y v ≤ 5 * (degree Q v : Int) - excess Q v :=
  capacity h4 cap w sub v

example (h4 : K4Free G) (cap : Cap G) (h : 33 ≤ highCount G)
    (w : Witness G Q) (n : WitnessCore.order Q ≤ 26) (rows : PrivateInput G Q) :
    AllCaps Q ∧ 13*(2*edges Q-8*(order Q : Int)) ≤ 19*(order Q : Int) ∧ edges Q ≤ 123 := by
  have b := common_caps h4 cap (room_of_33 h4 h) w n rows
  exact ⟨b,by rw [← twice_edges]; exact transport b,at_most_123 b n⟩

example (m : Minimal Q) : edges Q ≤ triangles Q :=
  (rank_iff Q).mp (triangle_rank m)

example (p : Offers) (ok : Reciprocal Q p) :
    7426554*(order Q : Int) + 6*27834010*(triangles Q-edges Q) ≤ total (score Q p) :=
  round13_total ok

example (h4 : K4Free G) (cap : Cap G) (h : 33 ≤ highCount G)
    (data : Inputs G rows) : WitnessCore.OrderFloor G 27 :=
  fun _ w => order27 h4 cap (room_of_33 h4 h) data w

example (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : 26 ≤ highCount G) (floor : WitnessCore.OrderFloor G 16)
    (data : Inputs G rows) : highCount G ≤ 40 :=
  entry26 h4 cap bad h floor data

example (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : 33 ≤ highCount G) (data : Inputs G rows) : highCount G ≤ 40 :=
  entry33 h4 cap bad h data

example (h4 : K4Free G) (cap : Cap G) (diam : Complete G) (h : 33 ≤ highCount G)
    (floor : Floor125 G) (hall : Hall27 G) (hist : Histogram27 G)
    (w : Witness G Q) : WitnessCore.order Q ≠ 27 :=
  exclude27 h4 cap diam h floor hall hist w

example (h4 : K4Free G) (cap : Cap G) (diam : Complete G) (h : 33 ≤ highCount G)
    (data : Inputs G rows) (floor : Floor125 G) (hall : Hall27 G) (hist : Histogram27 G) :
    WitnessCore.OrderFloor G 28 :=
  fun _ w => order28 h4 cap diam h data floor hall hist w

example (h4 : K4Free G) (cap : Cap G) (diam : Complete G) (bad : ¬ Colourable (marked G))
    (h : 33 ≤ highCount G) (data : Inputs G rows)
    (floor : Floor125 G) (hall : Hall27 G) (hist : Histogram27 G) : highCount G ≤ 39 :=
  high39 h4 cap diam bad h data floor hall hist

#check exterior15
#check loss_budget
#check triangle_rank
#check round13_total
#check entry33
#check high39
#check reduced_range

end Erdos151.Order67.Exterior41
