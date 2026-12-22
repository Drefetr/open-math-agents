import order67_lean.master.BusyBill36
import order67_lean.master.BusyContacts36

/-! Two ways of summing the charges at uncovered low vertices. -/
namespace Erdos151.Order67.Master.Spend36.Sloped.Busy
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {x : V}

noncomputable def demand (G : Host) (b : Book) (x v : V) : Int :=
  keep (Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v) (rate b (highBare G v))

noncomputable def room (G : Host) (b : Book) (v : V) : Int :=
  keep (Reduction.bareDegree G v < 6) (36*rate b (highBare G v))

private theorem rate_nonneg (b : Book) (t : Nat) : 0 ≤ rate b t := by
  unfold rate
  split <;> split <;> split <;> omega

private theorem rate_mono (b : Book) {a d : Nat} (hd : a ≤ d) : rate b d ≤ rate b a := by
  have h (i z : Nat) :
      (if d ≤ i then (z : Int) else 0) ≤ (if a ≤ i then (z : Int) else 0) := by
    split <;> split <;> omega
  exact Int.add_le_add (Int.add_le_add (h 0 _) (h 1 _)) (h 2 _)

theorem rate_room (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 36)
    (p : Exterior G) (b : Book) (v : V) :
    Exterior41.total (fun x => demand G b x v) ≤ room G b v := by
  have pure (y) (hy : high G y) := p.pure y
    (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hy)
  by_cases a : Reduction.bareDegree G v < 6
  · have inc : count (fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v) ≤ Reduction.highCount G :=
      count_mono fun _ z => by have := z.1; omega
    unfold demand room
    rw [total_keep,keep,if_pos a]
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (h ▸ inc : count _ ≤ 36)) (rate_nonneg _ _)
  have highV : high G v := Nat.le_of_not_lt a
  have none : count (fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v) = 0 := by
    apply count_empty
    rintro x ⟨hx,z⟩
    obtain ⟨y,e,w⟩ := done x v z.1.symm z.2.1
    exact z.2.2 ⟨y,Pure.anchor (pure x (by unfold high; omega)) (G.symm e),
      Pure.bare_rev (Pure.anchor (pure v highV) (G.symm w))⟩
  unfold demand room
  rw [total_keep,none,keep,if_neg a]
  simp

def CapDoubles (G : Host) (n : Nat) : Prop :=
  ∀ x, Reduction.bareDegree G x = 12 → noContact G x = 3 → count (double35 G x) ≤ n

variable {n : Nat}

theorem price_root (f : Facts G) (done : Complete G) (p : Exterior G)
    (b : Book) (ok : Good n b) (bound : CapDoubles G n) (hx : Reduction.bareDegree G x = 12) :
    (b.fee (highBare G x) : Int) *
      (2*((highBare G x:Int)+count (double35 G x)+2*noContact G x)) ≤
      b.cap (highBare G x) + Exterior41.total (demand G b x) := by
  let z := noContact G x
  let k := count (double35 G x)
  have hz : z ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : k ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  have ht := highBare_le G x
  have use (v : V) (hv : Pure.zeros G x v) :
      highBare G v + k + z + (if z = 3 then 1 else 0) ≤ 13 :=
    busy_point36 f done p hx v hv
  have possible : k + z + (if z = 3 then 1 else 0) ≤ 13 := by
    by_cases haveV : ∃ v, Pure.zeros G x v
    · obtain ⟨v,hv⟩ := haveV
      have := use v hv
      omega
    have ne : z = 0 := count_empty fun v h => haveV ⟨v,h⟩
    rw [ne]; simp; omega
  have rate_bound : (z : Int)*rate b (cutoff k z) ≤ Exterior41.total (demand G b x) := by
    change (count (Pure.zeros G x) : Int)*_ ≤ _
    rw [← total_keep]
    apply Exterior41.total_le
    intro v
    by_cases hv : Pure.zeros G x v
    · have := use v hv
      simp only [demand,keep,hx,hv,if_true,and_self]
      exact rate_mono b (by unfold cutoff; omega)
    simp [demand,keep,hv]
  have test := List.all_eq_true.mp ok (highBare G x) (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp test k (List.mem_range.mpr (by omega))
  have price := of_decide_eq_true (List.all_eq_true.mp row z (List.mem_range.mpr (by omega)))
  exact Int.le_trans (price possible (bound x hx)) (Int.add_le_add_left rate_bound _)

private theorem measured (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 36)
    (p : Exterior G) (b : Book) (ok : Good n b) (bound : CapDoubles G n) (x : V) :
    room G b x - Exterior41.total (demand G b x) ≤
      addV b (Reduction.bareDegree G x) (highBare G x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) := by
  by_cases hx : Reduction.bareDegree G x = 12
  · have mass := Int.mul_le_mul_of_nonneg_left (low_bill f p h hx)
      (Int.natCast_nonneg (b.fee (highBare G x)))
    rw [Int.mul_add (↑(b.fee (highBare G x)) : Int) (Exterior41.total _)] at mass
    have price := price_root f done p b ok bound hx
    have eq : Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) =
        (b.fee (highBare G x) : Int)*Exterior41.total
          (fun y => keep (Reduction.Bare G x y) (supply G y)) := by
      rw [← total_mul]
      apply Exterior41.total_congr
      intro y
      by_cases e : Reduction.Bare G x y <;> simp [addE,hx,keep,e,supply]
    rw [eq]
    have off : ¬ Reduction.bareDegree G x < 6 := by omega
    have r0 : room G b x = 0 := by simp [room,keep,off]
    rw [r0,addV,if_pos hx]
    omega
  have none : Exterior41.total (demand G b x) = 0 := by
    unfold demand
    simp [keep,hx]
  rw [none]
  by_cases low : Reduction.bareDegree G x < 6 <;> simp [room,keep,addV,addE,hx,low]

theorem busy_rows (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 36)
    (p : Exterior G) (b : Book) (ok : Good n b) (bound : CapDoubles G n) :
    0 ≤ Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) +
      Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y)))) := by
  have total := Exterior41.total_le (measured f done h p b ok bound)
  rw [total_sub,total_add,transpose (demand G b)] at total
  exact Int.le_trans (Int.sub_nonneg_of_le (Exterior41.total_le (rate_room f done h p b))) total

end Erdos151.Order67.Master.Spend36.Sloped.Busy
