import Bid162

/-! The scalar price generator and the column implementation agree on
    acceptance. Only the two deletion coordinates acquire a crossing term.
    The other four use the existing proof-producing generator directly. -/
namespace Erdos151.Cap20
open Erdos151.PriceCheck Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)

namespace Scalar

def choices (p : Model) (b : Bid) (m : ℤ) (pre : Bool) : List ℤ :=
  (allRows p true).flatMap fun x =>
    ((labels x).filter fun t =>
      if pre then decide (m ≤ p.height t.1 t.2)
      else decide (p.height t.1 t.2 ≤ m)).map fun t =>
        p.pick b.toBid m x pre t.1 t.2 + (b.crossing:ℤ)*(2*t.2-x.b-x.h)

def price (p : Model) (b : Bid) (s k : ℕ) (m : ℤ) : Bounds :=
  { pricedBounds p b.toBid s k m with
    pre := estimate (choices p b m true)
    last := estimate (choices p b m false) }

def accepts (p : Model) (b : Bid) (s k : ℕ) (m : ℤ) : Bool :=
  decide (p.total (price p b s k m) s k < p.target b.toBid s k m)

private theorem interval_iff {l u i : ℕ} : i ∈ interval l u ↔ l ≤ i ∧ i ≤ u := by
  refine ⟨?_,fun h => in_interval h.1 h.2⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hj
  omega

private theorem signed_iff {l u i : ℤ} : i ∈ signed l u ↔ l ≤ i ∧ i ≤ u := by
  refine ⟨?_,fun h => in_signed h.1 h.2⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hj
  omega

private theorem row_iff {x : CutRow} {t : Bool} :
    x ∈ allRows model162 t ↔ ValidRow x ∧ x.live = t := by
  constructor
  · intro hx
    obtain ⟨z,hz,hx⟩ := List.mem_flatMap.mp hx
    unfold rows at hx
    split at hx
    · contradiction
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    simp only [interval_iff,model162] at hz hb ha hw
    cases t <;> simp [ValidRow,CutRow.d] at hw ⊢ <;> omega
  · rintro ⟨v,h⟩
    obtain ⟨hz,hx⟩ := in_rows (p:=model162) v h
    exact List.mem_flatMap.mpr ⟨_,in_interval (Nat.zero_le _) hz,hx⟩

variable {m : ℤ} {b : Bid} {s k : ℕ}

private theorem pick_mem {x : CutRow} (v : ValidRow x) (on : x.live = true)
    {e B : ℤ} (a : 0 ≤ e) (c : e ≤ x.excess) (d : x.h ≤ B) (f : B ≤ x.b)
    {pre : Bool} (h : if pre then m ≤ 3*e+2*B-24 else 3*e+2*B-24 ≤ m) :
    b.selected m x pre e B ∈ choices model162 b m pre := by
  refine List.mem_flatMap.mpr ⟨x,row_iff.mpr ⟨v,on⟩,List.mem_map.mpr
    ⟨(e,B),List.mem_filter.mpr ⟨in_labels a c d f,?_⟩,rfl⟩⟩
  cases pre <;> exact decide_eq_true h

private theorem nonempty (lo : -21 ≤ m) (hi : m ≤ 12) (pre : Bool) :
    choices model162 b m pre ≠ [] := by
  let x : CutRow := ⟨20,0,0,20,true⟩
  have v : ValidRow x := by unfold ValidRow; decide
  have h : b.selected m x pre (if pre then 12 else 0) 0 ∈ choices model162 b m pre := by
    apply pick_mem v rfl
    all_goals cases pre <;> simp [x,CutRow.h,CutRow.excess] <;> omega
  exact List.ne_nil_of_mem h

theorem fits (ok : accepts model162 b s k m) :
    b.fits s k m (price model162 b s k m) := by
  have cost : total162 (price model162 b s k m) s k < b.target s k m := of_decide_eq_true ok
  simp only [Bid.fits,price,pricedBounds,combine,generatedIdle,generatedLive,generatedDegree,idleEstimate,liveEstimate,degreeEstimate] at cost ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,cost⟩
  · intro x v h
    exact estimate_upper (List.mem_map.mpr ⟨x,row_iff.mpr ⟨v,h⟩,rfl⟩ :
      b.off s x ∈ (allRows model162 false).map (model162.host b.toBid s))
  · intro x v h
    exact estimate_upper (List.mem_map.mpr ⟨x,row_iff.mpr ⟨v,h⟩,rfl⟩ :
      b.surv m x ∈ (allRows model162 true).map (model162.stay b.toBid m))
  · intro x v h e B a c d f hit
    exact estimate_upper (pick_mem (b:=b) (m:=m) (pre:=true) v h a c d f hit)
  · intro x v h e B a c d f hit
    exact estimate_upper (pick_mem (b:=b) (m:=m) (pre:=false) v h a c d f hit)
  · intro j hj
    exact estimate_upper (List.mem_map.mpr ⟨j,in_interval (Nat.zero_le _) hj,rfl⟩ :
      b.line k false j ∈ (interval 0 20).map (model162.line b.toBid k false))
  · intro j hj
    exact estimate_upper (List.mem_map.mpr ⟨j,in_interval (Nat.zero_le _) hj,rfl⟩ :
      b.line k true j ∈ (interval 0 20).map (model162.line b.toBid k true))

private theorem map_bound {α : Type} {xs : List α} (i : α) (hi : i ∈ xs)
    (f : α → ℤ) {u : ℤ} (h : ∀ x ∈ xs, f x ≤ u) :
    estimate (xs.map f) ≤ u := by
  apply (estimate_le_iff (List.ne_nil_of_mem (List.mem_map_of_mem hi)) _).mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h x hx

private theorem pick_bound (lo : -21 ≤ m) (hi : m ≤ 12) (pre : Bool) {u : ℤ}
    (h : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
      (x.h:ℤ) ≤ B → B ≤ x.b → (if pre then m ≤ 3*e+2*B-24 else 3*e+2*B-24 ≤ m) →
      b.selected m x pre e B ≤ u) : estimate (choices model162 b m pre) ≤ u := by
  apply (estimate_le_iff (nonempty lo hi pre) _).mpr
  intro y hy
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨v,on⟩ := row_iff.mp hx
  obtain ⟨⟨e,B⟩,ht,rfl⟩ := List.mem_map.mp hy
  obtain ⟨mem,hit⟩ := List.mem_filter.mp ht
  obtain ⟨e',he,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨B',hb,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨a,c⟩ := signed_iff.mp he
  obtain ⟨d,f⟩ := signed_iff.mp hb
  apply h x v on _ _ a c d f
  cases pre <;> exact of_decide_eq_true hit

theorem accepts_of_fits (lo : -21 ≤ m) (hi : m ≤ 12) {l : Bounds} (fit : b.fits s k m l) :
    accepts model162 b s k m := by
  obtain ⟨off,stay,pre,last,d0,d1,budget⟩ := fit
  have o := map_bound (xs:=allRows model162 false) ⟨0,0,0,0,false⟩
    (row_iff.mpr ⟨by unfold ValidRow; decide,rfl⟩) (model162.host b.toBid s)
    (fun x hx => off x (row_iff.mp hx).1 (row_iff.mp hx).2)
  have a := map_bound (xs:=allRows model162 true) ⟨8,0,0,8,true⟩
    (row_iff.mpr ⟨by unfold ValidRow; decide,rfl⟩) (model162.stay b.toBid m)
    (fun x hx => stay x (row_iff.mp hx).1 (row_iff.mp hx).2)
  have p := pick_bound (b:=b) lo hi true pre
  have z := pick_bound (b:=b) lo hi false last
  have u := map_bound (xs:=interval 0 20) 0 (in_interval le_rfl (by decide)) (b.line k false)
    (fun j hj => d0 j (interval_iff.mp hj).2)
  have v := map_bound (xs:=interval 0 20) 0 (in_interval le_rfl (by decide)) (b.line k true)
    (fun j hj => d1 j (interval_iff.mp hj).2)
  apply decide_eq_true
  refine lt_of_le_of_lt ?_ budget
  simp only [Model.total,total162,price,pricedBounds,combine,generatedIdle,generatedLive,generatedDegree,idleEstimate,liveEstimate,degreeEstimate]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
      (mul_le_mul_of_nonneg_left p (by positivity))) z)
    (mul_le_mul_of_nonneg_left o (by positivity)))
    (mul_le_mul_of_nonneg_left u (by positivity)))
    (mul_le_mul_of_nonneg_left v (by positivity))

#print axioms fits
#print axioms accepts_of_fits
end Scalar
end Erdos151.Cap20
