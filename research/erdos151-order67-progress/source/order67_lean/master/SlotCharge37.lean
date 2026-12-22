import order67_lean.master.SlotCount37
import order67_lean.master.Pin37

/-! Count occurrences both ways, using the number of single users of
high anchors to lower bound the number of doubles. The two thresholds
are used on the same host, so their prices can be added. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices PureSide.Loose
open scoped Classical
open private Pure.single Pure.single_bound Pure.anchor from order67_lean.lowerprices.Pure
open private users from order67_lean.master.Pin37
variable {G : Host} {x v : V}

theorem high_doubles (cap : Cap G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 12) :
    count (singles G x) - j G x - highBare G x ≤ count (double35 G x) := by
  let low : Set67 := fun u =>
    singles G x u ∧ ∃ y, Reduction.Bare G x y ∧ ¬ high G y ∧ Reduction.Bare G u y
  let tall : Set67 := fun y => Reduction.Bare G x y ∧ high G y
  let tag (u y : V) := tall y ∧ Pure.single G x y u
  have charge (u : V) : keep (singles G x u) 1 ≤ keep (low u) 1 +
      Exterior41.total (fun y => keep (tag u y) 1) := by
    rw [indicator]
    by_cases s : singles G x u
    · obtain ⟨y,e,b⟩ := users u s
      have a := Pure.anchor pure e
      by_cases hi : high G y
      · have pos : count (fun i => i = y) ≤ count (tag u) :=
          count_mono fun i h => h.symm ▸ ⟨⟨a,hi⟩,s.1,s.2,e,b⟩
        rw [count_singleton] at pos
        rw [keep,if_pos s,keep]
        split <;> omega
      have l : low u := ⟨s,y,a,hi,b⟩
      rw [keep,if_pos s,keep,if_pos l]
      omega
    rw [keep,if_neg s,keep]
    split <;> omega
  have bound (y : V) : Exterior41.total (fun u => keep (tag u y) 1) ≤
      keep (tall y) 1 + keep (double35 G x y) 1 := by
    by_cases h : tall y
    · have top := (Pure.single_bound cap h.1).1
      rw [d] at top
      simp only [tag,h,true_and,indicator]
      rw [keep,if_pos trivial,keep]
      split
      · omega
      next bad =>
        have ne : count (Pure.single G x y) ≠ 2 := fun e => bad ⟨h.1,h.2,e⟩
        omega
    have nope : ¬ double35 G x y := fun t => h ⟨t.1,t.2.1⟩
    simp [tag,h,keep,nope]
  have a := Exterior41.total_le charge
  have b := Exterior41.total_le bound
  rw [indicator,total_add,indicator,transpose] at a
  rw [total_add,indicator,indicator] at b
  change count (singles G x) - count low - count tall ≤ _
  omega

def need (n b t z i : Nat) : Nat :=
  if b = 12 ∧ n ≤ i - t + z then z else 0

noncomputable def slot (G : Host) (n : Nat) (x : V) : Int :=
  (need n (Reduction.bareDegree G x) (highBare G x) (noContact G x)
    (count (singles G x) - j G x) : Int)

theorem charge (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (stop : NoSigning G)
    (n : Nat) (hn : n = 11 ∨ n = 12) :
    Exterior41.total (slot G n) ≤
    Exterior41.total (fun y => keep (¬ high G y) (supply n (highBare G y))) := by
  let part : PureSide.Partition G := ⟨p.pure,p.exactMarks⟩
  have row (x : V) : slot G n x ≤ Exterior41.total (fun y => keep (uses G n y x) 1) := by
    rw [indicator]
    unfold slot need
    split
    · next h =>
      have pure := p.pure x (fun a => by
        have := WitnessCore.active_low f.free f.cap a
        omega)
      have := high_doubles f.cap pure h.1
      exact Int.ofNat_le.mpr (count_mono fun y a => ⟨h.1,a,by omega⟩)
    omega
  have col (y : V) : Exterior41.total (fun x => keep (uses G n y x) 1) ≤
      keep (¬ high G y) (supply n (highBare G y)) := by
    rw [indicator,keep]
    split
    · exact Int.ofNat_le.mpr (count_uses f part done stop y n hn)
    next bad =>
      have none : count (uses G n y) = 0 := count_empty fun _ h =>
        bad (Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap
          (active_zero f part done h.1 h.2.1)))
      rw [none]
      decide
  have all := Exterior41.total_le row
  rw [transpose] at all
  exact Int.le_trans all (Exterior41.total_le col)

end Erdos151.Order67.Master.Conflict37
