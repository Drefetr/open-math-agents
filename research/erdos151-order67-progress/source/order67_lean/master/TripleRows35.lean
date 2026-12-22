import order67_lean.master.TripleContacts35
import order67_lean.master.TripleChecker35
import order67_lean.master.BusyRows35
import order67_lean.master.BusyTriangle35

/-! Use the sparse-triangle hypothesis only in the local occupancy sum. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private rate_mono from order67_lean.master.BusyRows35
variable {G : Host} {x : V}

theorem triple_price (f : Facts G) (done : Complete G) (p : Exterior G)
    (b : Book) (c : Nat → Nat) (ok : allGood b c) (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → 1 + count (double35 G v) ≤ 8) (hx : Reduction.bareDegree G x = 12) :
    (b.fee (highBare G x) : Int) *
      (2*((highBare G x:Int)+count (double35 G x)+2*noContact G x)) +
      (c (highBare G x) : Int)*(2*allLimit (highBare G x) (count (double35 G x)) (noContact G x)) ≤
      b.cap (highBare G x) + Exterior41.total (demand G b x) := by
  let z := noContact G x
  let k := count (double35 G x)
  have hz : z ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : k ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  have ht := highBare_le G x
  have use (v : V) (hv : Pure.zeros G x v) :
      highBare G v + k + z + (if z = 3 then 1 else 0) ≤ 13 :=
    busy_point35 f done p hx v hv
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
  exact Int.le_trans (price possible (none x hx)) (Int.add_le_add_left rate_bound _)

private theorem triple_measured (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 35) (small : count (sparse35 G 1) ≤ 1)
    (p : Exterior G) (b : Book) (c : Nat → Nat) (ok : allGood b c) (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → 1 + count (double35 G v) ≤ 8) (x : V) :
    room G b x - Exterior41.total (demand G b x) ≤
      addV (extraBook b c) (Reduction.bareDegree G x) (highBare G x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (allE b c (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) := by
  by_cases hx : Reduction.bareDegree G x = 12
  · have mass := Int.mul_le_mul_of_nonneg_left (low_bill f p h hx)
      (Int.natCast_nonneg (b.fee (highBare G x)))
    rw [Int.mul_add (↑(b.fee (highBare G x)) : Int) (Exterior41.total _)] at mass
    have mass2 := Int.mul_le_mul_of_nonneg_left (all_bill f done p h small hx)
      (Int.natCast_nonneg (c (highBare G x)))
    rw [Int.mul_add (↑(c (highBare G x)) : Int) (Exterior41.total _)] at mass2
    have price := triple_price f done p b c ok none hx
    have eq : Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (allE b c (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) =
        (b.fee (highBare G x) : Int)*Exterior41.total
          (fun y => keep (Reduction.Bare G x y) (supply G y)) +
        (c (highBare G x) : Int)*Exterior41.total (fun y => keep (Reduction.Bare G x y)
          (2*((Reduction.bareDegree G y:Int) - highBare G y))) := by
      rw [← total_mul,← total_mul,← total_add]
      apply Exterior41.total_congr
      intro y
      by_cases e : Reduction.Bare G x y <;> simp [allE,addE,hx,keep,e,supply]
    rw [eq]
    have off : ¬ Reduction.bareDegree G x < 6 := by omega
    have r0 : room G b x = 0 := by simp [room,keep,off]
    rw [r0,addV,if_pos hx]
    simp only [extraBook,Int.natCast_add,Int.add_mul]
    omega
  have none : Exterior41.total (demand G b x) = 0 := by
    unfold demand
    simp [keep,hx]
  rw [none]
  by_cases low : Reduction.bareDegree G x < 6 <;> simp [room,keep,addV,allE,addE,hx,low,extraBook,rate]

theorem triple_rows (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 35) (small : count (sparse35 G 1) ≤ 1)
    (p : Exterior G) (b : Book) (c : Nat → Nat) (ok : allGood b c) (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → 1 + count (double35 G v) ≤ 8) :
    0 ≤ Exterior41.total (fun x => addV (extraBook b c) (Reduction.bareDegree G x) (highBare G x)) +
      Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (allE b c (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y)))) := by
  have total := Exterior41.total_le (triple_measured f done h small p b c ok none)
  rw [total_sub,total_add,transpose (demand G b)] at total
  exact Int.le_trans (Int.sub_nonneg_of_le (Exterior41.total_le (rate_room f done h p b))) total

theorem triple_exclude (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → 1 + count (double35 G v) ≤ 8) (tri : busyTri35 G 2)
    (small : count (sparse35 G 1) ≤ 1) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = 1378) (ok : TriplePrice) : False := by
  obtain ⟨b,c,j,P,cells,q,g,ok,hp⟩ := ok
  apply allAssess f stop done h p pr root slope he hw _ hp
  have bound := triple_rows f done h small p b c ok none
  have sz : 3 ≤ count (sparse35 G 2) := by
    obtain ⟨a,d,c,t,ha,hd,hc⟩ := tri
    have l : count (fun z => z = c) < count (fun z => z = d ∨ z = c) :=
      count_lt (fun _ x => Or.inr x) (v := d) (.inl rfl) (fun e => G.loopless _ (e ▸ t.2.1))
    rw [count_singleton] at l
    have u : count (fun z => z = d ∨ z = c) < count (sparse35 G 2) := by
      refine count_lt ?_ ha ?_
      · rintro _ (rfl|rfl)
        · exact hd
        exact hc
      rintro (rfl|rfl)
      · exact G.loopless _ t.1
      exact G.loopless _ t.2.2
    omega
  have point (x : V) :
      addV (extraBook b c) (Reduction.bareDegree G x) (highBare G x) + keep (sparse35 G 2 x) (35*(j:Int)) ≤
        addV (extraBook (raise b j) c) (Reduction.bareDegree G x) (highBare G x) := by
    by_cases small : Reduction.bareDegree G x < 6
    · have ne : Reduction.bareDegree G x ≠ 12 := by omega
      by_cases t : highBare G x ≤ 2 <;> by_cases a : active G x <;>
        simp [addV,extraBook,raise,rate,ne,small,sparse35,t,a,keep]
      all_goals omega
    have na : ¬ active G x := fun a => (by have := WitnessCore.active_low f.free f.cap a; omega)
    simp [addV,extraBook,raise,small,sparse35,na,keep]
  have sum := Exterior41.total_le point
  rw [total_add,total_keep] at sum
  have more := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz)
    (show 0 ≤ 35*(j:Int) by omega)
  simp only [allE,addE,raise] at bound ⊢
  unfold raise at sum
  omega

end Erdos151.Order67.Master.Spend35.Sloped.Busy
