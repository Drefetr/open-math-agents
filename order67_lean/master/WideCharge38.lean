import order67_lean.master.WideCut38
import order67_lean.master.WideLink38
import order67_lean.master.Spend38

/-! An unsaturated ten-event at degree twelve may have no high
contact. At most 39 high centres can charge it. The remaining
unsaturated events have full degree and pay from the link budget. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices Conflict37
open PureSide.Wide (jobs signed sat active_zero)
open private PureSide.Wide.allowance from order67_lean.master.WideCount37
open scoped Classical
variable {G : Host}

private theorem count_jobs (f : Facts G) (p : PureSide.Partition G) (done : Complete G)
    (stop : NoSigning G) (h : Reduction.highCount G ≤ 39)
    (v : V) (n : Nat) (hn : n = 10 ∨ n = 11 ∨ n = 12) :
    count (jobs G n v) ≤ supply n (highBare G v) (degree G v) := by
  by_cases has : ∃ x, jobs G n v x
  case neg =>
    rw [count_empty (fun i q => has ⟨i,q⟩)]
    exact Nat.zero_le _
  obtain ⟨x,hx,hv,ne⟩ := has
  have d := degree_le f.free f.cap v
  have := signed f done p hx hv
  by_cases e : n + highBare G v + 1 < degree G v
  · by_cases a : degree G v = 13
    · have bound := PureSide.Wide.allowance f p done
        (fun q => link_active f (PureSide.positive p q) q) n (by omega) v a (by omega)
      unfold supply PureSide.Wide.supply
      split at bound <;> split_ifs <;> omega
    have small : count (jobs G n v) ≤ Reduction.highCount G :=
      count_mono fun _ q => by have := q.1; omega
    rw [supply,if_pos (by omega)]
    omega
  have sub : count (jobs G n v) ≤ count (fun y => Reduction.bareDegree G y = 12 ∧
      Pure.zeros G y v ∧ highBare G v + count (doubles G y) + noContact G y + 1 = degree G v) := by
    apply count_mono
    rintro y ⟨hy,t,ny⟩
    have := signed f done p hy t
    exact ⟨hy,t,by omega⟩
  have := sat f done stop p v
  unfold supply PureSide.Wide.supply
  split_ifs <;> omega

theorem charge (f : Facts G) (p : Exterior G) (done : Complete G) (stop : NoSigning G)
    (h : Reduction.highCount G ≤ 39)
    (n : Nat) (hn : n = 10 ∨ n = 11 ∨ n = 12) :
    Exterior41.total (PureSide.Wide.slot G n) ≤
    Exterior41.total (fun y => keep (¬ high G y) (supply n (highBare G y) (degree G y))) := by
  let part : PureSide.Partition G := ⟨p.pure,p.exactMarks⟩
  have row (x : V) : PureSide.Wide.slot G n x ≤ Exterior41.total (fun y => keep (jobs G n y x) 1) := by
    rw [indicator]
    unfold PureSide.Wide.slot PureSide.Wide.need
    split
    · next h =>
      have pure := p.pure x (fun a => by
        have := WitnessCore.active_low f.free f.cap a
        omega)
      have := excessDouble12 pure h.1 f.cap
      exact Int.ofNat_le.mpr (count_mono fun y a => ⟨h.1,a,by omega⟩)
    omega
  have col (y : V) : Exterior41.total (fun x => keep (jobs G n y x) 1) ≤
      keep (¬ high G y) (supply n (highBare G y) (degree G y)) := by
    rw [indicator,keep]
    split
    · exact Int.ofNat_le.mpr (count_jobs f part done stop h y n hn)
    next bad =>
      have none : count (jobs G n y) = 0 := count_empty fun _ h =>
        bad (Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap
          (active_zero f part done h.1 h.2.1)))
      rw [none]
      decide
  have all := Exterior41.total_le row
  rw [transpose] at all
  exact Int.le_trans all (Exterior41.total_le col)

end Erdos151.Order67.Master.Spend38.Sloped.Wide
