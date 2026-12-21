import order67_lean.master.H38LowRoot
import order67_lean.master.H38LiteBill

/-! If the only low neighbour is active, it already destroys every
witness. Otherwise its edge pays the price of one additional deletion. -/
namespace Erdos151.Order67.Master.H38Lite
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open Small35 (low debit lows Pure stay)
open private H38Low.live from order67_lean.master.H38LowRoot
open scoped Classical
variable {G : Host} {x : V}

theorem root_le (f : Facts G) (l : Lower) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 38) (sz : supportSize G = 28)
    (p : Pure G) (hx : high G x) :
    Small35.floor 1 (degree G x) (low G x) + 2 * neighbours (Selection.bareNet G) (Small35.weight G) x ≤
    Selection.width G + premium (Reduction.bareDegree G x) (highBare G x) *
      neighbours (Selection.bareNet G) (fun y => if Selection.inactive G y then (1:Int) else 0) x := by
  have base := H38Low.root_le f l fl h sz p hx
  have eq : neighbours (Selection.bareNet G) (fun y => if Selection.inactive G y then (1:Int) else 0) x =
      (into (Selection.bareNet G) (Selection.inactive G) x:Int) := by
    unfold neighbours into
    rw [←indicator]
    apply Exterior41.total_congr
    intro y
    by_cases a : Selection.inactive G y <;> by_cases b : (Selection.bareNet G).adj x y <;> simp [keep,a,b]
  rw [eq,premium]
  have htop := highBare_le G x
  have ht := Initial34.ht G x
  have deg := p x hx
  by_cases one : Reduction.bareDegree G x = highBare G x + 1
  · have unit : low G x = 1 := by unfold low;omega
    rw [if_pos one,unit,Small35.floor,if_neg (by decide : ¬ (1:Nat)<1)]
    rw [unit,Small35.floor,if_pos (by decide : (1:Nat)<2),if_neg (by decide : ¬ (2<(2:Nat) ∧ 1≤(1:Nat)))] at base
    by_cases pos : 1 ≤ into (Selection.bareNet G) (Selection.inactive G) x
    · have t := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr pos)
        (le_max_left (0:Int) (minimum12 (Reduction.bareDegree G x) 0 - minimum12 (Reduction.bareDegree G x) 1))
      rw [deg] at base ⊢
      omega
    have proper : Colourable (inherited G (highExterior G x)) := by
      apply Classical.byContradiction
      intro bad
      have miss : Selection.r G x = 0 :=
        count_empty fun _ a => (WitnessCore.live_subset
          (H38Low.live fl sz bad a.1)).2.2 a.2.1
      have := Across.bare_inactive f.free f.cap x
      omega
    rw [show into (Selection.bareNet G) (Selection.inactive G) x = 0 by omega]
    unfold Small35.weight
    rw [pure_neighbours deg]
    obtain ⟨r,L,_,_⟩ := completedLinks f.free
    have hl := high_link L x
    have width := high_width G x
    have z : degree (marked G) x = 0 := by have := degree_split G x; omega
    simp [highLink,z] at hl
    have fees := Selection32.validReduced12 l.nine l.ten
    have size := high_exterior_size G x
    have t := high_terminal (x := x) f.cap (fun _ h => h) proper (fees _)
    rw [show count (highExterior G x) = 66-degree G x-0 by omega] at t
    unfold minimum12
    omega
  rw [if_neg one,Int.zero_mul,Int.add_zero]
  have same : Small35.floor 1 (degree G x) (low G x) = Small35.floor 2 (degree G x) (low G x) := by
    unfold Small35.floor low
    repeat' split
    all_goals omega
  rw [same]
  exact base

end Erdos151.Order67.Master.H38Lite
