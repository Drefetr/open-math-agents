import Generator179

/-! An obstruction to *price separation*. These weighted rows need not
    describe a graph. They prevent the scalar checker accepting any bid
    at support 94, deletion count 35 and peak -20. -/
namespace Erdos151.Cap21.Limit
open Erdos151.PriceCheck Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Slice Bounds)

def atOrder (n : ℕ) : Model := { model179 with
  n := n
  host := fun b s x =>
    b.u*x.bareFlow + b.v*x.markFlow + (b.paid:ℤ)*x.width +
      b.inactive*(if x.live then 0 else x.width) +
      (b.f:ℤ)*x.activeAt bill21 n + (b.g:ℤ)*x.inactiveAt bill21 s +
      (b.h:ℤ)*x.hitAt bill21 21 s + ((b.root:ℤ)+b.energy)*x.excess }

theorem same : atOrder 179 = model179 := rfl

inductive Role where
  | stay | pre | last | idle | d0 | d1
  deriving DecidableEq
open Role

structure Sample where
  role : Role
  x : CutRow
  e : ℤ
  B : ℤ
  d : ℕ

namespace Sample
variable (y : Sample)
def graph := y.role ≠ d0 ∧ y.role ≠ d1
def gone := y.role = pre ∨ y.role = last
def onSet := y.role = stay ∨ y.gone

instance : Decidable y.graph := by unfold graph; infer_instance
instance : Decidable y.gone := by unfold gone; infer_instance
instance : Decidable y.onSet := by unfold onSet; infer_instance

def ok : Prop :=
  (y.graph → ValidRow y.x ∧ y.x.live = decide y.onSet) ∧
  (y.gone → 0 ≤ y.e ∧ y.e ≤ y.x.excess ∧ y.x.h ≤ y.B ∧ y.B ≤ y.x.b) ∧
  (y.role = pre → -20 ≤ 3*y.e+2*y.B-26) ∧
  (y.role = last → 3*y.e+2*y.B-26 ≤ -20) ∧ y.d ≤ 21
instance : Decidable y.ok := by unfold ok ValidRow; infer_instance

def limit (l : Bounds) : ℤ :=
  match y.role with
  | stay => l.stay
  | pre => l.pre
  | last => l.last
  | idle => l.idle
  | d0 => l.d0
  | d1 => l.d1

def bareFlow := if y.graph then y.x.bareFlow else 0
def markFlow := if y.graph then y.x.markFlow else 0
def inactive : ℤ :=
  if y.gone then -(2*(y.x.h:ℤ)+y.x.r) else
  if y.role = idle then y.x.width else if y.role = d0 then -(y.d:ℤ) else 0
def z (n : ℕ) : ℤ :=
  if y.graph then 0 else
    ((n-36:ℕ):ℤ)*y.d - 2*((y.d:ℤ)*y.d + flo20 (n-36-y.d-1))
def paid : ℤ :=
  if y.graph then y.x.width - (if y.gone then 16+2*y.e+4*y.B else 0) else -(y.d:ℤ)
def crossing : ℤ := if y.gone then 2*y.B-y.x.b-y.x.h else 0
def f (n : ℕ) := if y.graph then y.x.activeAt bill21 n else 0
def g := if y.graph then y.x.inactiveAt bill21 (if y.role = idle then 94 else 0) else 0
def h := if y.graph then y.x.hitAt bill21 21 (if y.role = idle then 94 else 0) else 0
def root := if y.graph then y.x.excess else 0
def energy := y.root - (if y.role = pre then 2*y.e else 0)
def reserve : ℤ := if y.role = stay ∧ 2*(y.x.h:ℤ) ≤ 6 then 1 else 0

def early (r : ℤ) := y.role = pre ∧ r ≤ 3*y.e+2*y.B-26
instance (r : ℤ) : Decidable (y.early r) := by unfold early; infer_instance
def c (r : ℤ) : ℤ := if y.onSet then
    if y.early r then 8 else max 0 (min y.x.excess ((r-1+2*(13-(y.x.h:ℤ)))/3))
  else 0
def t (r : ℤ) : ℤ := if y.onSet then
    if y.early r then 8+(y.x.a:ℤ) else
      y.x.excess - min (max 0 ((3*y.x.excess+2*(y.x.b:ℤ)-26-r+3)/3)) (max 0 y.x.excess)
  else 0
def loss (r : ℤ) : ℤ := if y.early r then 0 else if y.role = pre then 2*y.e else 0

def value (n : ℕ) (b : Bid) : ℤ :=
  b.u*y.bareFlow + b.v*y.markFlow + b.inactive*y.inactive +
  (b.z:ℤ)*y.z n + (b.paid:ℤ)*y.paid + (b.crossing:ℤ)*y.crossing +
  (b.f:ℤ)*y.f n + (b.g:ℤ)*y.g + (b.h:ℤ)*y.h +
  (b.root:ℤ)*y.root + (b.energy:ℤ)*y.energy + (b.reserve:ℤ)*y.reserve +
  (b.cuts.map fun j => j.value (-20) (y.c j.r) (y.t j.r) (y.loss j.r)).sum

private theorem row {x : CutRow} {on : Bool} (v : ValidRow x) (l : x.live = on) (n : ℕ) :
    x ∈ allRows (atOrder n) on := by
  obtain ⟨hz,hx⟩ := in_rows (p:=atOrder n) v l
  exact List.mem_flatMap.mpr ⟨_,in_interval (Nat.zero_le _) hz,hx⟩

private theorem changeCut (j : Slice) (n : ℕ) (a : y.onSet) :
    j.value (-20) (y.c j.r) (y.t j.r) (y.loss j.r) =
      (atOrder n).cut j (-20) y.x (decide (y.role = pre)) y.e y.B := by
  simp only [c,t,loss,a,if_true,Model.cut,Model.height,Model.width,atOrder,model179,
    early,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
  by_cases h : y.role = pre ∧ j.r ≤ 3*y.e+2*y.B-26 <;> simp [h]

private theorem noCut (js : List Slice) (a : ¬y.onSet) :
    (js.map fun j => j.value (-20) (y.c j.r) (y.t j.r) (y.loss j.r)).sum = 0 := by
  have p : y.role ≠ pre := fun e => a (Or.inr (Or.inl e))
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [c,t,loss,a,p,early,Erdos151.Cap19.Slice.value]

private theorem pick (n : ℕ) (b : Bid) (v : y.ok) (g : y.gone) :
    y.value n b ∈ Scalar.choices (atOrder n) b (-20) (decide (y.role = pre)) := by
  have a : y.onSet := Or.inr g
  have h : y.graph := by unfold graph; unfold gone at g; rcases g with h|h <;> simp [h]
  obtain ⟨vx,l⟩ := v.1 h
  rw [decide_eq_true a] at l
  obtain ⟨he,hx,lh,ub⟩ := v.2.1 g
  refine List.mem_flatMap.mpr ⟨y.x,row vx l n,List.mem_map.mpr
    ⟨(y.e,y.B),List.mem_filter.mpr ⟨in_labels he hx lh ub,?_⟩,?_⟩⟩
  · split
    · rename_i e
      exact decide_eq_true (v.2.2.1 (of_decide_eq_true e))
    · rename_i e
      exact decide_eq_true (v.2.2.2.1 (g.resolve_left (fun p => e (decide_eq_true p))))
  · have i : y.role ≠ idle := by unfold gone at g; rcases g with e|e <;> simp [e]
    have s : y.role ≠ stay := by unfold gone at g; rcases g with e|e <;> simp [e]
    simp only [value,bareFlow,markFlow,inactive,z,paid,crossing,f,Sample.g,Sample.h,
      root,energy,reserve,h,g,s,i,if_true,if_false,false_and,Model.pick,Scalar.offer,
      changeCut y _ n a,decide_eq_true_eq]
    simp only [atOrder,l,if_true]
    split <;> ring

set_option maxHeartbeats 800000 in
theorem bound (n : ℕ) (b : Bid) (v : y.ok) :
    y.value n b ≤ y.limit (Scalar.price (atOrder n) b 94 35 (-20)) := by
  let p := atOrder n
  have small := v.2.2.2.2
  unfold limit
  cases e : y.role <;> simp only [Scalar.price,Erdos151.Cap20.Scalar.price,Scalar.offer,pricedBounds,combine,generatedIdle,generatedLive,generatedDegree,
    idleEstimate,liveEstimate,degreeEstimate]
  case pre =>
    have m := y.pick n b v (Or.inl e)
    rw [decide_eq_true e] at m
    exact estimate_upper m
  case last =>
    have m := y.pick n b v (Or.inr e)
    simp only [e,reduceCtorEq,decide_false] at m
    exact estimate_upper m
  case stay =>
    have a : y.onSet := Or.inl e
    obtain ⟨vx,l⟩ := v.1 (by simp [graph,e])
    rw [decide_eq_true a] at l
    have u : p.stay b.toBid (-20) y.x ≤
        estimate ((allRows p true).map (p.stay b.toBid (-20))) :=
      estimate_upper (List.mem_map.mpr ⟨_,row vx l n,rfl⟩)
    have eq : y.value n b = p.stay b.toBid (-20) y.x := by
      simp only [value,bareFlow,markFlow,inactive,z,paid,crossing,f,g,h,root,energy,reserve,
        graph,gone,changeCut y _ n a,Model.stay]
      simp [p,atOrder,model179,Model.width,l,e,Model.cut]
      ring
    rw [eq]
    exact u
  case idle =>
    obtain ⟨vx,l⟩ := v.1 (by simp [graph,e])
    have a : ¬ y.onSet := by simp [onSet,gone,e]
    rw [decide_eq_false a] at l
    have u : p.host b.toBid 94 y.x ≤ estimate ((allRows p false).map (p.host b.toBid 94)) :=
      estimate_upper (List.mem_map.mpr ⟨_,row vx l n,rfl⟩)
    have eq : y.value n b = p.host b.toBid 94 y.x := by
      simp only [value,noCut y _ a]
      simp [bareFlow,markFlow,inactive,z,paid,crossing,f,g,h,root,energy,reserve,
        graph,gone,p,atOrder,e,l]
      ring
    rw [eq]
    exact u
  all_goals
    have a : ¬ y.onSet := by simp [onSet,gone,e]
    have eq : y.value n b = p.line b.toBid 35 (decide (y.role = d1)) y.d := by
      simp only [value,noCut y _ a]
      simp [bareFlow,markFlow,inactive,z,paid,crossing,f,g,h,root,energy,reserve,
        graph,gone,p,atOrder,model179,Model.line,e,Nat.sub_sub]
      ring
    rw [eq]
    simp only [e,decide_true,reduceCtorEq,decide_false]
    exact estimate_upper (List.mem_map.mpr ⟨y.d,in_interval (Nat.zero_le _) small,rfl⟩)

end Sample
#print axioms Sample.bound
end Erdos151.Cap21.Limit
