import order67_lean.master.NineBudget22
import order67_lean.master.NineCost22

/-! Bundle large-position masks under supersets which have the same
closed-star certificate. The small list only suggests supersets.
The kernel checks the graph test and coverage of every adverse mask. -/
namespace Erdos151.Order67.Master.NineStart
open PathRank Price22

noncomputable def options (g : Group) (m : Nat) : List Nat :=
  if m = 481 ∧ g.rows = [88,448,224,385,161,276,7,30,42] then [353]
  else if m = 365 ∧ g.rows = [88,320,224,385,161,276,7,28,42] then [364,361]
  else if 7 ≤ bits 9 m then [0] else [m]

noncomputable def compareAt (g : Group) (m t : Nat) : Bool :=
  decide (cost g m t ≤ 120 + 24*(bits g.rows.length t : Int)) ||
    ((t == 0 || decide (cost g m t ≤ 181 + 24*(bits g.rows.length t : Int))) &&
      (options g m).any fun u => t &&& u == t)

noncomputable def compareAll (g : Group) (m : Nat) : Bool :=
  decide (cost g m 0 ≤ 120) ||
    (decide (m < 512) && (options g m).all (test g m) &&
      (List.range 512).all fun t => t &&& m != t || compareAt g m t)

noncomputable def accepts (g : Group) : Bool :=
  g.rows.length != 9 || g.masks.all fun m =>
    !g.accept m || !PriceSmall.valid g m || compareAll g m

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
private theorem s0 : batch0.all accepts = true := by decide +kernel
private theorem s1 : batch1.all accepts = true := by decide +kernel
private theorem s2 : batch2.all accepts = true := by decide +kernel
private theorem s3 : batch3.all accepts = true := by decide +kernel
private theorem s4 : batch4.all accepts = true := by decide +kernel
private theorem s5 : batch5.all accepts = true := by decide +kernel
private theorem s6 : batch6.all accepts = true := by decide +kernel
private theorem s7 : batch7.all accepts = true := by decide +kernel
private theorem s8 : batch8.all accepts = true := by decide +kernel
private theorem s9 : batch9.all accepts = true := by decide +kernel
private theorem s10 : batch10.all accepts = true := by decide +kernel
private theorem s11 : batch11.all accepts = true := by decide +kernel
private theorem s12 : batch12.all accepts = true := by decide +kernel

theorem certified : book.all accepts = true := by
  simp only [book,List.all_append,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,Bool.and_self]

end Erdos151.Order67.Master.NineStart
