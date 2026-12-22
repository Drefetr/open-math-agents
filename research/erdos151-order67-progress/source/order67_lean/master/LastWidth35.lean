import order67_lean.master.EightDouble35
import order67_lean.master.FrontExclude35
import order67_lean.master.Crossing35

/-! A hypothetical counterexample at 35 highs must have a spanning
139-edge witness. All pure twelves have at most seven double groups
when three outsiders are uncovered. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem last_width35 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (h : Reduction.highCount G = 35) :
    Spend35.Exterior G ∧ exc (J G) = 22 ∧ Selection.width G = 1378 ∧
    Spend35.busyRoot35 G 7 ∧ ¬ Spend35.busyRoot35 G 8 := by
  obtain ⟨db,hi,top,_⟩ := tight35 a l f stop done h fl
  by_cases many : 8 ≤ crossing G
  · obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
    have size := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
    exact (exclude_many35 f stop done h a.paths l.nine l.ten fl size
      (support32_floor a f) (top many) db many).elim
  obtain ⟨zero,size⟩ := crossing35 a l f stop done h fl (by omega)
  have p := Spend35.exterior_of_zero f stop done h zero
  have lo := support32_floor a f size
  rcases Spend35.busy_range35 l f stop done h fl p hi with small|⟨e,range⟩
  · omega
  have price := Spend35.Sloped.width_debt35 f stop done h p
  have debtEq := debt_identity G
  rw [crossing_identity f.free] at debtEq
  have limit : shortfall G (active G) ≤ 2 := by omega
  have no := EightDouble.no_eight a f done p e limit
  obtain ⟨seven,last⟩ := Spend35.sparse_range35 l f stop done h fl p e
  exact ⟨p,e,last.resolve_right no,seven,no⟩

end Erdos151.Order67.Master
