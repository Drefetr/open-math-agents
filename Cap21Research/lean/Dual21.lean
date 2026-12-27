import Limit21

/-! Weak duality for a grid cell. The signed flows must cancel exactly.
    Every other column may have surplus. -/
namespace Erdos151.Cap21.Limit
open Erdos151.PriceCheck Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Slice Bounds)
open Role

abbrev Profile := List (ℕ × Sample)

def ws (L : Profile) (f : Sample → ℤ) : ℤ :=
  (L.map fun a => (a.1:ℤ)*f a.2).sum

private theorem add (L : Profile) (f g : Sample → ℤ) :
    ws L (fun y => f y + g y) = ws L f + ws L g := by
  induction L with
  | nil => simp [ws]
  | cons a L ih =>
    simp only [ws,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem sub (L : Profile) (f g : Sample → ℤ) :
    ws L (fun y => f y - g y) = ws L f - ws L g := by
  induction L with
  | nil => simp [ws]
  | cons a L ih =>
    simp only [ws,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem scale (L : Profile) (k : ℤ) (f : Sample → ℤ) :
    ws L (fun y => k * f y) = k * ws L f := by
  induction L with
  | nil => simp [ws]
  | cons a L ih =>
    simp only [ws,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem mono {L : Profile} {f g : Sample → ℤ}
    (h : ∀ a ∈ L, f a.2 ≤ g a.2) : ws L f ≤ ws L g := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (Int.natCast_nonneg _))
      (ih fun b hb => h b (by simp [hb]))

def count (L : Profile) (r : Role) : ℤ := ws L (fun y => if y.role = r then 1 else 0)

def cut (L : Profile) (D r : ℤ) : Prop :=
  296*D ≤ ws L (fun y => y.c r) ∧
  296*D ≤ ws L (fun y => y.t r) ∧
  247*D ≤ ws L (fun y => y.c r - y.loss r) ∧
  247*D ≤ ws L (fun y => y.t r - y.loss r)
instance (L : Profile) (D r : ℤ) : Decidable (cut L D r) := by unfold cut; infer_instance

def feasible (n : ℕ) (D : ℤ) (L : Profile) : Prop :=
  0 < D ∧ (L.all fun a => decide a.2.ok) ∧
  count L stay = 58*D ∧ count L pre = 35*D ∧ count L last = D ∧
  count L idle = ((n-94:ℕ):ℤ)*D ∧ count L d0 = 2*((n-94:ℕ):ℤ)*D ∧ count L d1 = 116*D ∧
  ws L Sample.bareFlow = 0 ∧ ws L Sample.markFlow = 0 ∧ ws L Sample.inactive = 0 ∧
  0 ≤ ws L (fun y => y.z n) ∧ 0 ≤ ws L Sample.paid ∧ 0 ≤ ws L Sample.crossing ∧
  888*D ≤ ws L (fun y => y.f n) ∧ 0 ≤ ws L Sample.g ∧ 0 ≤ ws L Sample.h ∧
  296*D ≤ ws L Sample.root ∧ 247*D ≤ ws L Sample.energy ∧ 19*D ≤ ws L Sample.reserve ∧
  (signed (-19) 13).all (fun r => decide (cut L D r))

instance (n : ℕ) (D : ℤ) (L : Profile) : Decidable (feasible n D L) := by
  unfold feasible
  infer_instance

private theorem high {y : Sample} (v : y.ok) {r : ℤ} (hr : 13 < r) :
    y.root ≤ y.c r ∧ y.root ≤ y.t r ∧
    y.energy ≤ y.c r - y.loss r ∧ y.energy ≤ y.t r - y.loss r := by
  have no : ¬ y.early r := by
    rintro ⟨h,u⟩
    have a : y.gone := Or.inl h
    obtain ⟨_,x,_,b⟩ := v.2.1 a
    obtain ⟨⟨_,d,_,q,_⟩,l⟩ := v.1 (by simp [Sample.graph,h])
    rw [decide_eq_true (show y.onSet from Or.inr a)] at l
    simp [CutRow.d] at d
    simp [CutRow.excess,l] at x
    omega
  simp only [Sample.energy,Sample.root,Sample.c,Sample.t,Sample.loss,no,if_false]
  by_cases g : y.graph
  · obtain ⟨⟨_,d,_,q,u⟩,l⟩ := v.1 g
    simp [CutRow.d] at d
    by_cases a : y.onSet
    · rw [decide_eq_true a] at l
      have := u l
      simp only [g,a,if_true,CutRow.excess,l,CutRow.h]
      omega
    · rw [decide_eq_false a] at l
      simp [g,a,CutRow.excess,l]
  · have a : ¬y.onSet := by
      unfold Sample.graph at g
      unfold Sample.onSet Sample.gone
      cases h : y.role <;> simp_all
    simp [g,a]

private theorem cuts {D : ℤ} {L : Profile} (ok : ∀ a ∈ L, a.2.ok)
    (root : 296*D ≤ ws L Sample.root) (en : 247*D ≤ ws L Sample.energy)
    (tab : (signed (-19) 13).all fun r => decide (cut L D r)) (js : List Slice) :
    D*(js.map fun j => j.value (-20) 296 296 49).sum ≤
      ws L (fun y => (js.map fun j => j.value (-20) (y.c j.r) (y.t j.r) (y.loss j.r)).sum) := by
  have valid (r) (lo : -20 < r) : cut L D r := by
    by_cases h : r ≤ 13
    · exact of_decide_eq_true (List.all_eq_true.mp tab r (in_signed (by omega) h))
    have e := fun a ha => high (ok a ha) (show 13 < r by omega)
    exact ⟨root.trans (mono fun a ha => (e a ha).1),
      root.trans (mono fun a ha => (e a ha).2.1),
      en.trans (mono fun a ha => (e a ha).2.2.1),
      en.trans (mono fun a ha => (e a ha).2.2.2)⟩
  have zero : ws L (fun _ => 0) = 0 := by simp [ws]
  induction js with
  | nil => simp only [List.map_nil,List.sum_nil,mul_zero,zero,le_refl]
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,add,mul_add]
    apply add_le_add _ ih
    by_cases h : -20 < j.r
    · obtain ⟨a,b,c,d⟩ := valid j.r h
      simp only [Erdos151.Cap19.Slice.value,if_pos h,add,scale]
      have p := mul_le_mul_of_nonneg_left a (Int.natCast_nonneg j.c)
      have q := mul_le_mul_of_nonneg_left b (Int.natCast_nonneg j.t)
      have u := mul_le_mul_of_nonneg_left c (Int.natCast_nonneg j.cs)
      have w := mul_le_mul_of_nonneg_left d (Int.natCast_nonneg j.ts)
      linarith only [p,q,u,w]
    · simp only [Erdos151.Cap19.Slice.value,if_neg h,zero,mul_zero,le_refl]

theorem limit_formula (L : Profile) (l : Bounds) :
    ws L (fun y => y.limit l) =
      l.stay*count L stay + l.pre*count L pre + l.last*count L last +
      l.idle*count L idle + l.d0*count L d0 + l.d1*count L d1 := by
  simp only [count,← scale,← add]
  congr 1
  funext y
  cases e : y.role <;> simp [Sample.limit,e]

/- Keep the payment and crossing terms for stronger terminal tests. -/
set_option maxHeartbeats 1800000 in
theorem priced_lower {n : ℕ} {L : Profile} {D : ℤ} (h : feasible n D L) (b : Bid) :
    D*(atOrder n).target b.toBid 94 35 (-20) + (b.paid : ℤ)*ws L Sample.paid +
      (b.crossing : ℤ)*ws L Sample.crossing ≤ ws L (fun y => y.value n b) := by
  obtain ⟨_,ok,_,_,_,_,_,_,u,v,w,z,_,_,f,g,h,root,energy,reserve,tab⟩ := h
  have good : ∀ a ∈ L, a.2.ok := fun a ha => of_decide_eq_true (List.all_eq_true.mp ok a ha)
  have k := cuts good root energy tab b.cuts
  have hz := mul_nonneg (Int.natCast_nonneg b.z) z
  have hf := mul_le_mul_of_nonneg_left f (Int.natCast_nonneg b.f)
  have hg := mul_nonneg (Int.natCast_nonneg b.g) g
  have hh := mul_nonneg (Int.natCast_nonneg b.h) h
  have hr := mul_le_mul_of_nonneg_left root (Int.natCast_nonneg b.root)
  have he := mul_le_mul_of_nonneg_left energy (Int.natCast_nonneg b.energy)
  have hs := mul_le_mul_of_nonneg_left reserve (Int.natCast_nonneg b.reserve)
  have base : (atOrder n).base 35 = 296 := rfl
  have disc : (atOrder n).loss 94 35 = 49 := by change model179.loss 94 35 = 49; decide
  have q : ((atOrder n).q - 1 : ℕ) = 19 := rfl
  simp only [Sample.value,add,scale,Model.target,base,disc,q,u,v,w,Nat.cast_ofNat]
  linarith only [k,hz,hf,hg,hh,hr,he,hs]

set_option maxHeartbeats 1800000 in
theorem obstruction {n : ℕ} {L : Profile} {D : ℤ} (h : feasible n D L) (b : Bid) :
    Scalar.accepts (atOrder n) b 94 35 (-20) = false := by
  have bound := priced_lower h b
  obtain ⟨pos,ok,stay,pre,last,idle,d0,d1,_,_,_,_,paid,cross,_⟩ := h
  have good : ∀ a ∈ L, a.2.ok := fun a ha => of_decide_eq_true (List.all_eq_true.mp ok a ha)
  let l := Scalar.price (atOrder n) b 94 35 (-20)
  have upper : ws L (fun y => y.value n b) ≤ D*(atOrder n).total l 94 35 := by
    refine le_trans (mono (g:=fun y => y.limit l) fun a ha => a.2.bound n b (good a ha)) ?_
    rw [limit_formula,stay,pre,last,idle,d0,d1]
    simp only [Model.total,atOrder]
    norm_num
    exact le_of_eq (by ring)
  have lower : D*(atOrder n).target b.toBid 94 35 (-20) ≤ ws L (fun y => y.value n b) := by
    have hp := mul_nonneg (Int.natCast_nonneg b.paid) paid
    have hc := mul_nonneg (Int.natCast_nonneg b.crossing) cross
    omega
  apply Bool.eq_false_iff.mpr
  intro win
  exact not_lt_of_ge (lower.trans upper) (mul_lt_mul_of_pos_left (of_decide_eq_true win) pos)

#print axioms priced_lower
#print axioms obstruction
end Erdos151.Cap21.Limit
