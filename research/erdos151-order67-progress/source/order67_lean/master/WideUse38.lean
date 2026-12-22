import order67_lean.master.CnfUse38
import order67_lean.master.WidePrice38
import order67_lean.master.WidePorts38
import order67_lean.master.WideProject38
import order67_lean.master.WideQ38
import order67_lean.master.WideCharge38

/-! Translate the local option, projected comparison and rounded
conflict inequalities into a single incidence inequality. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices PurePrices Conflict37 Lower33
open scoped Classical
open private keep_ADD keep_MUL from order67_lean.master.PurePrices
open private Conflict.dom_row from order67_lean.master.CnfUse38
variable {G : Host} {e w lim : Int} {u v o : Nat}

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
  have pure := Spend38.high_pure p a x (show high G x by unfold high; omega)
  have := excessDouble12 pure d f.cap
  have := degree_le f.free f.cap y
  omega

noncomputable def resource (G : Host) (n : Nat) (x : V) : Int :=
  (PureSide.Wide.need n (Reduction.bareDegree G x) (highBare G x) (noContact G x)
    (count (singles G x)-j G x) (j G x) : Int)

noncomputable def outlay (G : Host) (u v o : Nat) (x : V) : Int :=
  (u:Int)*resource G 11 x + (v:Int)*resource G 12 x + (o:Int)*resource G 10 x

private theorem local_row (f : Facts G) (p : Exterior G)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (ports : Ports G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w) (x : V) (r : Rate)
    (okg : r.g = 0 ∨ highBare G x < Reduction.bareDegree G x)
    (ok : (if Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12 then
      options (supportSize G) u v o r (Reduction.bareDegree G x) (highBare G x) e w lim
      else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0 ∧ r.g = 0 ∧ r.q = 0)) = true) :
    0 ≤ outlay G u v o x + r.fill - (r.pin:Int)*(2*((supportSize G:Int)-(Selection.r G x:Int))) +
      (r.pin:Int)*neighbours (Selection.bareNet G)
        (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x +
      (r.port:Int)*neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
        (min (14-(Reduction.bareDegree G x:Int)) ((Reduction.bareDegree G y:Int)-highBare G y))) x +
      (r.conflict:Int)*neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
        (hcap (Reduction.bareDegree G y) (degree G y) - 1 -
          ((Reduction.bareDegree G y:Int)-highBare G y))) x +
      (r.g:Int)*neighbours (Selection.bareNet G) (credit G) x +
      (r.q:Int)*neighbours (Selection.bareNet G) (rounded G) x := by
  split at ok
  case isFalse hd =>
    obtain ⟨a,b,c,d,fg,fq⟩ := of_decide_eq_true ok
    have bad : Reduction.bareDegree G x ≠ 12 := fun e => hd (.inr e)
    simp [outlay,resource,PureSide.Wide.need,bad,a,b,c,d,fg,fq]
  case isTrue d =>
    have hi : high G x := by unfold high; omega
    have pure := Spend38.high_pure p a x hi
    obtain ⟨le,units⟩ := Spend38.partition_units f p a done pr d
    have fee := lookup ok units (extra f p done a ports x)
    unfold localPrice at fee
    unfold outlay resource
    have c := Int.mul_le_mul_of_nonneg_left (sharpCnf f p a cap bill d) (Int.natCast_nonneg r.conflict)
    have po := Int.mul_le_mul_of_nonneg_left (port f.cap pure).1 (Int.natCast_nonneg r.port)
    have pi := Spend38.pin p pure hi
    have qu := Int.mul_le_mul_of_nonneg_left (wideQ f p a cap bill d) (Int.natCast_nonneg r.q)
    have gu : (r.g:Int)*cutG (supportSize G) (Reduction.bareDegree G x) (highBare G x)
          (noContact G x) (count (singles G x)-j G x) (j G x) e w ≤
        (r.g:Int)*neighbours (Selection.bareNet G) (credit G) x := by
      rcases okg with z|lt
      · simp [z]
      exact Int.mul_le_mul_of_nonneg_left (wideG f p a root slope low ub d (Nat.ne_of_lt lt))
        (Int.natCast_nonneg _)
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

theorem measure (f : Facts G) (p : Exterior G)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (ports : Ports G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (x : V) (r : Rate)
    (ok : allowedRate (supportSize G) u v o r (Reduction.bareDegree G x) (highBare G x) e w lim = true) :
    0 ≤ outlay G u v o x + bonus (supportSize G) r (Reduction.bareDegree G x) (highBare G x) + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (transfer r (Reduction.bareDegree G x)
        (Reduction.bareDegree G y) (highBare G y) (degree G y))) := by
  rw [allowedRate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have localH := local_row f p a done pr cap bill ports root slope low ub x r ok.2 ok.1.1
  have dm := Conflict.dom_row f p a done x r.dom ok.1.2
  have tr (y : V) : transfer r (Reduction.bareDegree G x) (Reduction.bareDegree G y)
        (highBare G y) (degree G y) =
      (r.pin:Int)*((Reduction.bareDegree G y:Int)-highBare G y) +
      (r.port:Int)*keep (¬ high G y)
        (min (14-(Reduction.bareDegree G x:Int)) ((Reduction.bareDegree G y:Int)-highBare G y)) +
      (r.conflict:Int)*keep (¬ high G y)
        (hcap (Reduction.bareDegree G y) (degree G y) - 1 - ((Reduction.bareDegree G y:Int)-highBare G y)) +
      (r.dom:Int)*keep (high G y) ((Reduction.bareDegree G y:Int)-highBare G y) +
      (r.g:Int)*credit G y + (r.q:Int)*rounded G y := by
    by_cases low : 6 ≤ Reduction.bareDegree G y
    · simp [transfer,credit,rounded,high,keep,low]
    simp [transfer,credit,rounded,high,keep,low]
  simp only [tr,keep_ADD,keep_MUL,total_add,total_mul]
  simp only [neighbours,Selection.bareNet] at localH dm
  rw [bonus,← r_eq a x]
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Wide
