import order67_lean.master.Mask22

/-! Each mixed-edge fee is paid once, by its heavier endpoint. The
remaining transfers run from large vertices to neighbouring nines. -/
namespace Erdos151.Order67.Master.Price22
open Reduction Exterior41 PathRank
open scoped Classical
open private PathRank.transport from order67_lean.pathrank.SeedSlack
variable {Q : Host} {x : V} {g : Group} {m t : Nat}

noncomputable def nineFee (Q : Host) (x y : V) : Int :=
  fee9 (joint Q x y (fun _ => True)) (joint Q x y (fun z => degree Q z ≠ 8))
    (joint Q x y (fun z => 10 ≤ degree Q z))

noncomputable def baseFee (Q : Host) (x y : V) : Int :=
  fee (joint Q x y (fun _ => True)) (joint Q x y (fun z => degree Q z ≠ 8))

private noncomputable def receipt (Q : Host) (x y : V) : Int :=
  if degree Q x = 8 then
    if degree Q y = 8 then 0 else
    if degree Q y = 9 then nineFee Q x y else baseFee Q x y
  else if degree Q x = 9 then keep (10 ≤ degree Q y) 24 + keep (11 ≤ degree Q y) 61
  else 0

noncomputable def signedFee (Q : Host) (x y : V) : Int :=
  receipt Q x y - receipt Q y x

noncomputable def net (Q : Host) (x : V) : Int := neighbours Q (signedFee Q x) x

theorem cancel (Q : Host) : total (net Q) = 0 := by
  let f := fun x y => keep (Q.adj x y) (signedFee Q x y)
  have eq : total (fun x => total (f x)) + total (fun y => total (fun x => f x y)) = 0 := by
    rw [← total_add, ← total_zero]
    apply total_congr
    intro x
    rw [← total_add, ← total_zero]
    apply total_congr
    intro y
    by_cases e : Q.adj x y
    · simp only [f,keep,if_pos e,if_pos (Q.symm e),signedFee]
      omega
    have ne : ¬ Q.adj y x := fun h => e (Q.symm h)
    simp [f,keep,e,ne]
  rw [← transpose f] at eq
  change total (fun x => total (f x)) = 0
  omega

private theorem swap9 (Q : Host) (x y : V) : nineFee Q y x = nineFee Q x y := by
  unfold nineFee
  rw [joint_swap Q y x,joint_swap Q y x,joint_swap Q y x]

private theorem swapBase (Q : Host) (x y : V) : baseFee Q y x = baseFee Q x y := by
  unfold baseFee
  rw [joint_swap Q y x,joint_swap Q y x]

theorem at_large (k : K4Free Q) (mq : Minimal Q) (d : 10 ≤ degree Q x) :
    300 ≤ 420 * ((degree Q x : Int)-8) + net Q x := by
  let R := Price20.heavy Q x
  let rate : Int := if 11 ≤ degree Q x then 85 else 24
  let l := fun i => keep (degree Q i = 8) (baseFee Q x i)
  have bound : neighbours Q l x + rate * (count R : Int) ≤ 420*((degree Q x : Int)-8)-300 :=
    large k mq d
  have cover : 0 ≤ net Q x + (neighbours Q l x + rate * (count R : Int)) := by
    unfold net neighbours
    rw [← indicator,← total_mul,← total_add,← total_add,← total_zero]
    apply total_le
    intro i
    by_cases h : Q.adj x i
    · have dx : degree Q x ≠ 8 := by omega
      have nx : degree Q x ≠ 9 := by omega
      by_cases li : degree Q i = 8
      · simp [keep,rate,R,Price20.heavy,h,li,l,signedFee,receipt,dx,nx,swapBase Q x i]
      simp [keep,rate,R,Price20.heavy,h,li,l,signedFee,receipt,dx,nx,d]
      split <;> (try split) <;> omega
    simp [keep,R,Price20.heavy,h]
  omega

theorem at_eight (d : degree Q x = 8) (y : V) :
    signedFee Q x y =
      if degree Q y = 8 then 0 else
      if degree Q y = 9 then nineFee Q x y else baseFee Q x y := by
  by_cases h : degree Q y = 8
  · simp [signedFee,receipt,d,h]
  simp [signedFee,receipt,d,h,keep]

private theorem at_nine (d : degree Q x = 9) (y : V) :
    signedFee Q x y =
      keep (10 ≤ degree Q y) 24 + keep (11 ≤ degree Q y) 61 -
      keep (degree Q y = 8) (nineFee Q x y) := by
  by_cases h : degree Q y = 8
  · simp [signedFee,receipt,d,h,keep,swap9 Q x y]
  simp [signedFee,receipt,d,h,keep]

private theorem net_nine (d : degree Q x = 9) :
    net Q x =
      (count (fun i => Q.adj x i ∧ 10 ≤ degree Q i) : Int) * 24 +
      (count (fun i => Q.adj x i ∧ 11 ≤ degree Q i) : Int) * 61 -
      neighbours Q (fun i => keep (degree Q i = 8) (nineFee Q x i)) x := by
  unfold net neighbours
  rw [← total_keep,← total_keep,← total_add,← total_sub]
  apply total_congr
  intro i
  by_cases h : Q.adj x i <;> by_cases b : 10 ≤ degree Q i <;>
    by_cases j : 11 ≤ degree Q i <;> simp [keep,h,b,j,at_nine d]

theorem nine_transfer (lo : MinEight Q) (d : degree Q x = 9) (c : Chart Q x g m)
    (mask : ∀ i : Fin g.rows.length, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i))
    (bd : cost g m t ≤ 120 + 24*(bits g.rows.length t : Int) +
      (if ∃ i, 11 ≤ degree Q (c.f i) then (61 : Int) else 0)) :
    300 ≤ 420 * ((degree Q x : Int)-8) + net Q x := by
  have eq : cost g m t = neighbours Q (fun i => keep (degree Q i = 8) (nineFee Q x i)) x := by
    unfold cost
    rw [← PathRank.transport c]
    congr 2
    funext i
    simp only [Function.comp_def,part9,c.codegree,c.commonHeavy lo,jointMask c mask,nineFee]
    have h := lo _ ⟨_,Q.symm (c.adj i)⟩
    by_cases e : m.testBit i.val = true
    · have di : degree Q (c.f i) ≠ 8 := by have := (c.heavy i).mp e; omega
      simp [keep,di,e]
    have di : degree Q (c.f i) = 8 := by
      have := mt (c.heavy i).mpr e
      omega
    simp [keep,di,e]
  rw [eq,manyMask c mask] at bd
  rw [net_nine d]
  split at bd
  · rename_i ex
    obtain ⟨i,h⟩ := ex
    have pos : count (fun y => y = c.f i) ≤ count (fun y => Q.adj x y ∧ 11 ≤ degree Q y) :=
      count_mono fun _ e => e.symm ▸ And.intro (c.adj i) h
    rw [count_singleton] at pos
    omega
  omega

end Erdos151.Order67.Master.Price22
