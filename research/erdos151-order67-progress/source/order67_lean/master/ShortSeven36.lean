import order67_lean.master.SevenDrop
import order67_lean.master.MixedSh

/-! A root with u bare neighbours in the active set loses at least u
vertices from the support. The order-28 floor bounds all subsequent
live deletions. This limits their energy charge even at high excess. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open private seven_floor_le from order67_lean.master.SevenDrop
variable {G : Host}

theorem short_seven (f : Facts G) (l : Lower) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (dh : debt G ≤ 57)
    (sz : supportSize G ≤ 31) {top u : Nat} (sm : top ≤ 52)
    (hi : exc (J G) ≤ top ∨ 8*(supportSize G : Int)-206 ≤ top)
    (x : V) (pure : degree G x = Reduction.bareDegree G x) (few : u ≤ Selection.r G x) :
    sevenFloor top (degree G x) u 0 +
      14 * neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x ≤
    7 * Selection.width G + neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int)) x := by
  obtain ⟨r,L,_⟩ := completedLinks f.free
  obtain ⟨j,S,good,sub,card,upper,_,bonus⟩ :=
    seven_walk f.free f.cap tables fl f.individual (by omega) x
  have lower := high_terminal f.cap sub good (Selection32.validReduced12 l.nine l.ten _)
  have link := high_link L x
  have mass := high_width G x
  have zero : degree (marked G) x = 0 := by have := degree_split G x; omega
  simp [highLink,zero] at link
  have fee := seven_floor_le (j := j) (d := degree G x) (u := u) (v := 0) sm (by
    have bound : sevenDrop u 0 = 8 * (u : Int) := by
      unfold sevenDrop highDrop
      repeat' split
      all_goals omega
    have := show 8*(Selection.r G x:Int) ≤ sevenDrop (Selection.r G x) (Selection.a G x)
      from le_max_right ..
    omega)
  unfold sevenValue minimum12 at fee
  rw [show 66 - degree G x - j = count S by omega] at fee
  have := seven_debt f.free f.cap x
  have pos : 0 ≤ neighbours G (fun v => (Selection.r G v : Int)) x := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro v
    unfold keep
    split
    · exact Int.natCast_nonneg _
    exact Int.le_refl _
  rw [pure_neighbours pure,pure_neighbours pure]
  split at fee <;> split at bonus <;> omega

end Erdos151.Order67.Master
