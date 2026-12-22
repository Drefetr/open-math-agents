import order67_lean.master.SlotHits37

/-! Count the zero occurrences of cost at least eleven. Without a high
neighbour, seven jobs consume the available slack. A positive high count
or a deficient degree forces a common pair of anchors. -/
namespace Erdos151.Order67.Master.PureSide.Loose
open Reduction Exterior41 LowerPrices Busy35
open scoped Classical
open private Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {v i x : V}

private theorem column (f : Facts G) (p : Partition G) (v i : V) :
    Exterior41.total (fun y => paid G v y i) ≤
      5 * keep ((marked G).adj v i) (excess G v i) := by
  unfold paid
  rw [total_keep]
  have sub : count (fun y => jobs G v y ∧ anchors G y v i) ≤ highBare G i :=
    count_mono fun y e => ⟨Pure.bare_rev e.2.1,by
      have := e.1.1
      omega⟩
  change (count (fun y => jobs G v y ∧ anchors G y v i) : Int) * excess G v i ≤
    5 * keep ((marked G).adj v i) (excess G v i)
  by_cases m : (marked G).adj v i
  · have := WitnessCore.active_low f.free f.cap (positive p m)
    have := highBare_le G i
    rw [keep,if_pos m]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (nonneg f p m)
  have z : count (fun y => jobs G v y ∧ anchors G y v i) = 0 :=
    count_empty fun _ h => m (marked_anchor h.1.2.1 i h.2)
  simp [keep,m,z]

private theorem count7 (f : Facts G) (p : Partition G) (done : Complete G) (v : V)
    (d : degree G v = 13) (zero : highBare G v = 0) : count (jobs G v) ≤ 7 := by
  have b := budget f (Or.inl d)
  rw [if_pos d,zero] at b
  have fuel := fuel_nonnegative G v
  have r := Exterior41.total_le (row f p done v)
  rw [total_keep,total_add,total_mul,transpose] at r
  change _ ≤ _ + 2 * Pay.fuel G v at r
  have c := Exterior41.total_le (column f p v)
  rw [total_mul] at c
  change Exterior41.total (fun y => Exterior41.total (fun x => paid G v x y)) ≤
    5 * neighbours (marked G) (excess G v) v at c
  have pos : 0 ≤ neighbours (marked G) (excess G v) v := by
    unfold neighbours
    rw [← Exterior41.total_zero]
    apply Exterior41.total_le
    intro y
    unfold keep
    split
    · exact nonneg f p ‹_›
    exact Int.le_refl _
  have low : 0 ≤ internal G v := by unfold internal; omega
  by_contra bad
  have m := Int.mul_le_mul_of_nonneg_right (show (8 : Int) ≤ count (jobs G v) by omega)
    (show 0 ≤ 6-internal G v by omega)
  omega

def uses (G : Host) (n : Nat) (v : V) : Set67 :=
  fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v ∧
    n ≤ count (double35 G x) + noContact G x

def supply (n t : Nat) : Nat :=
  if n = 11 ∧ t = 0 then 7 else if n+t ≤ 12 then 2 else 0

theorem count_uses (f : Facts G) (p : Partition G) (done : Complete G) (stop : NoSigning G)
    (v : V) (n : Nat) (hn : n = 11 ∨ n = 12) :
    count (uses G n v) ≤ supply n (highBare G v) := by
  by_cases has : ∃ x, uses G n v x
  case neg =>
    rw [count_empty (fun i h => has ⟨i,h⟩)]
    exact Nat.zero_le _
  obtain ⟨x,hx,hv,ne⟩ := has
  have := signed f done p hx hv
  have := degree_le f.free f.cap v
  by_cases e : n = 11 ∧ highBare G v = 0 ∧ degree G v = 13
  · rw [supply,if_pos ⟨e.1,e.2.1⟩]
    rw [e.1]
    exact count7 f p done v e.2.2 e.2.1
  have sub : count (uses G n v) ≤ count (fun y => Reduction.bareDegree G y = 12 ∧
      Pure.zeros G y v ∧ highBare G v + count (double35 G y) + noContact G y + 1 = degree G v) := by
    apply count_mono
    rintro y ⟨hy,t,ny⟩
    have := signed f done p hy t
    exact ⟨hy,t,by omega⟩
  have := sat f done stop p v
  unfold supply
  split_ifs <;> omega

end Erdos151.Order67.Master.PureSide.Loose
