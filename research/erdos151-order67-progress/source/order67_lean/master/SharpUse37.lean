import order67_lean.master.CnfUse37
import order67_lean.master.SharpPrice37
import order67_lean.master.SharpLink37
import order67_lean.master.ExcessDouble37
import order67_lean.master.WidePair37

/-! Interpret a rate at one root. The three independent estimates
use singleton counts, diameter, and the number of double groups. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.WideSlots
open Reduction Exterior41 LowerPrices PurePrices Conflict37
open scoped Classical
open private keep_ADD keep_MUL from order67_lean.master.PurePrices
variable {G : Host} {x : V} {lim : Int}


open private Conflict.dom_row from order67_lean.master.CnfUse37
variable {u v o : Nat}

def Ports (G : Host) : Prop :=
  ∀ x, Reduction.bareDegree G x = 12 →
    let z := noContact G x
    let r := Selection.r G x
    (z = 3 → j G x + 6 ≤ 2*r) ∧ (z = 2 → j G x + 2 ≤ 2*r) ∧ (z = 1 → j G x + 1 ≤ 2*r)

private theorem extra (f : Facts G) (p : Exterior G) (done : Complete G)
    (a : Initial34.Partition G) (ports : Ports G) (x : V) :
    more (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x)-j G x) (j G x) := by
  intro d
  have jh := ports x d
  dsimp only at jh
  rw [r_eq a x] at jh
  refine ⟨jh.1,jh.2.1,jh.2.2,?_⟩
  intro ne
  have exists_zero : ∃ y, Pure.zeros G x y := by
    by_contra no
    exact ne (count_empty (fun i h => no ⟨i,h⟩))
  obtain ⟨y,hy⟩ := exists_zero
  have top := PureSide.Wide.signed f done ⟨p.pure,p.exactMarks⟩ d hy
  have pure := high_pure p a x (show high G x by unfold high; omega)
  have := excessDouble12 pure d f.cap
  have := degree_le f.free f.cap y
  omega

noncomputable def resource (G : Host) (n : Nat) (x : V) : Int :=
  (PureSide.Wide.need n (Reduction.bareDegree G x) (highBare G x) (noContact G x)
    (count (singles G x)-j G x) (j G x) : Int)

noncomputable def outlay (G : Host) (u v o : Nat) (x : V) : Int :=
  (u:Int)*resource G 11 x + (v:Int)*resource G 12 x + (o:Int)*resource G 10 x

private theorem sharpCnf (f : Facts G) (p : Spend37.Exterior G) (a : Initial34.Partition G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12) :
    (demand (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x)-j G x) (j G x):Int) ≤ lim +
    neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (hcap (Reduction.bareDegree G y) (degree G y) - 1 -
        ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
  have root := high_pure p a x (show high G x by unfold high; omega)
  have price := Int.le_trans (bill x d) (capacity f.free root (high_pure p a))
  have e : neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (linkPairs (marked G) y - 2*((Reduction.bareDegree G y:Int)-highBare G y))) x ≤
      2 * neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (hcap (Reduction.bareDegree G y) (degree G y) - 1 -
        ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
    unfold neighbours
    rw [← total_mul]
    apply Exterior41.total_le
    intro y
    by_cases t : high G y
    · simp [t,keep]
    have a' : active G y := Classical.byContradiction fun n => t ((a y).mp n)
    have u := sharp_link f.free y a'
    have eq : hcap (Reduction.bareDegree G y) (degree G y) =
        ((degree (marked G) y : Int)-1)^2 / 4 + 1 := by
      unfold hcap
      rw [show (degree G y:Int)-Reduction.bareDegree G y = degree (marked G) y by
        have := degree_split G y; omega]
    have v : linkPairs (marked G) y = 2 * linkEdges (marked G) y := twice_edges _
    simp only [keep,if_pos t,eq]
    split <;> omega
  omega

private theorem local_row (f : Facts G) (p : Exterior G) (h : Reduction.highCount G = 37)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (ports : Ports G) (x : V) (r : Rate)
    (ok : (if Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12 then
      options u v o r (Reduction.bareDegree G x) (highBare G x) lim
      else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0)) = true) :
    0 ≤ outlay G u v o x + r.fill - (r.pin:Int)*(2*(30-(Selection.r G x:Int))) +
      (r.pin:Int)*neighbours (Selection.bareNet G)
        (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x +
      (r.port:Int)*neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
        (min (14-(Reduction.bareDegree G x:Int)) ((Reduction.bareDegree G y:Int)-highBare G y))) x +
      (r.conflict:Int)*neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
        (hcap (Reduction.bareDegree G y) (degree G y) - 1 -
          ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
  split at ok
  case isFalse hd =>
    obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
    have bad : Reduction.bareDegree G x ≠ 12 := fun e => hd (.inr e)
    simp [outlay,resource,PureSide.Wide.need,bad,a,b,c,d]
  case isTrue d =>
    have hi : high G x := by unfold high; omega
    have pure := high_pure p a x hi
    obtain ⟨le,units⟩ := partition_units f p h a done pr d
    have fee := lookup ok units (extra f p done a ports x)
    unfold localPrice Conflict.localPrice at fee
    unfold outlay resource
    have c := Int.mul_le_mul_of_nonneg_left (sharpCnf f p a cap bill d) (Int.natCast_nonneg r.conflict)
    have po := Int.mul_le_mul_of_nonneg_left (port f.cap pure).1 (Int.natCast_nonneg r.port)
    have pi := pin h pure hi
    have e : (Selection.r G x:Int) = (Reduction.bareDegree G x:Int)-highBare G x := by
      rw [r_eq a x]
      have := highBare_le G x
      omega
    rw [← e,show (count (singles G x):Int) = ((count (singles G x)-j G x:Nat):Int)+j G x by omega] at pi
    have row := Int.mul_le_mul_of_nonneg_left pi (Int.natCast_nonneg r.pin)
    rw [← Int.add_assoc (2*(noContact G x:Int)) _ (j G x:Int), Int.mul_add] at row
    rw [Int.mul_add] at c
    rw [Int.mul_sub (r.conflict:Int)] at fee
    omega

theorem measure (f : Facts G) (p : Exterior G) (h : Reduction.highCount G = 37)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (ports : Ports G)
    (x : V) (r : Rate)
    (ok : allowedRate u v o r (Reduction.bareDegree G x) (highBare G x) lim = true) :
    0 ≤ outlay G u v o x + bonus r (Reduction.bareDegree G x) (highBare G x) + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (transfer r (Reduction.bareDegree G x)
        (Reduction.bareDegree G y) (highBare G y) (degree G y))) := by
  rw [allowedRate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have localH := local_row f p h a done pr cap bill ports x r ok.1.1
  have dm := Conflict.dom_row f p a done x r.dom ok.1.2
  have tr (y : V) : transfer r (Reduction.bareDegree G x) (Reduction.bareDegree G y)
        (highBare G y) (degree G y) =
      (r.pin:Int)*((Reduction.bareDegree G y:Int)-highBare G y) +
      (r.port:Int)*keep (¬ high G y)
        (min (14-(Reduction.bareDegree G x:Int)) ((Reduction.bareDegree G y:Int)-highBare G y)) +
      (r.conflict:Int)*keep (¬ high G y)
        (hcap (Reduction.bareDegree G y) (degree G y) - 1 - ((Reduction.bareDegree G y:Int)-highBare G y)) +
      (r.dom:Int)*keep (high G y) ((Reduction.bareDegree G y:Int)-highBare G y) +
      (r.busy:Int)*Busy.supply G y := by
    by_cases low : 6 ≤ Reduction.bareDegree G y
    · simp [transfer,Busy.supply,high,keep,low,Nat.not_lt.mpr low]
    simp [transfer,Busy.supply,high,keep,low,Nat.lt_of_not_ge low]
  simp only [tr,keep_ADD,keep_MUL,total_add,total_mul]
  simp only [neighbours,Selection.bareNet] at localH dm
  rw [bonus,Conflict.bonus,← r_eq a x]
  simp only [ok.2,Int.natCast_zero,Int.zero_mul,Int.add_zero]
  omega

end Erdos151.Order67.Master.Spend37.Sloped.WideSlots
