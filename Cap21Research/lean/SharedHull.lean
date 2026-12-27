import SharedPrices

/-! On positive counts the only branch-dependent part of the fit is
    the target. Thus an offer closing a point in the polygon must
    close at least one vertex, with exactly the same fitted bounds. -/
namespace Erdos151.PriceCheck.Paired.Live.Shared
open Layers (Branch)
open Erdos151.Cap19 (Bounds)

def vertices : List Branch :=
  [⟨1,1⟩,⟨1,16⟩,⟨2,18⟩,⟨3,19⟩,⟨13,24⟩,⟨20,27⟩,⟨23,28⟩,⟨28,28⟩]

def region (b : Branch) : Bool :=
  let i := b.light
  let j := b.broad
  decide (0 < i ∧ i ≤ j ∧ j ≤ 28 ∧ j ≤ 2*i+14 ∧ j ≤ i+16 ∧
    2*j ≤ i+35 ∧ 7*j ≤ 3*i+129 ∧ 3*j ≤ i+61)

theorem segment {i j a b c d u v : ℤ}
    (pos : 0 ≤ v) (left : a ≤ i) (right : i ≤ c) (sep : a < c)
    (top : (c-a)*j ≤ (c-i)*b + (i-a)*d) :
    u*i+v*j ≤ u*a+v*b ∨ u*i+v*j ≤ u*c+v*d := by
  by_contra! both
  have combine : (c-a)*(u*i+v*j) ≤ (c-i)*(u*a+v*b) + (i-a)*(u*c+v*d) := by
    linear_combination v*top
  have h1 := mul_le_mul_of_nonneg_left (show u*a+v*b+1 ≤ u*i+v*j by omega)
    (sub_nonneg.mpr right)
  have h2 := mul_le_mul_of_nonneg_left (show u*c+v*d+1 ≤ u*i+v*j by omega)
    (sub_nonneg.mpr left)
  have : c ≤ a := by linear_combination combine + h1 + h2
  omega

theorem vertex_max {z : Branch} (ok : region z) (u v : ℤ) :
    ∃ t ∈ vertices, u*z.light+v*z.broad ≤ u*t.light+v*t.broad := by
  obtain ⟨i,j⟩ := z
  simp only [region,decide_eq_true_eq] at ok
  by_cases pos : 0 ≤ v
  · have step (a b c d : ℕ) (l : a ≤ i) (r : i ≤ c) (sep : a < c)
        (top : ((c:ℤ)-a)*j ≤ ((c:ℤ)-i)*b + ((i:ℤ)-a)*d)
        (x : (⟨a,b⟩ : Branch) ∈ vertices) (y : (⟨c,d⟩ : Branch) ∈ vertices) :
        ∃ t ∈ vertices, u*i+v*j ≤ u*t.light+v*t.broad := by
      rcases segment pos (by exact_mod_cast l) (by exact_mod_cast r) (by exact_mod_cast sep) top with h|h
      · exact ⟨_,x,h⟩
      · exact ⟨_,y,h⟩
    by_cases h : i ≤ 2
    · apply step 1 16 2 18 <;> first | decide | omega
    by_cases k : i ≤ 3
    · apply step 2 18 3 19 <;> first | decide | omega
    by_cases l : i ≤ 13
    · apply step 3 19 13 24 <;> first | decide | omega
    by_cases m : i ≤ 20
    · apply step 13 24 20 27 <;> first | decide | omega
    by_cases n : i ≤ 23
    · apply step 20 27 23 28 <;> first | decide | omega
    apply step 23 28 28 28 <;> first | decide | omega
  · have hj := mul_le_mul_of_nonpos_left (show (i:ℤ) ≤ j by omega) (show v ≤ 0 by omega)
    by_cases slope : 0 ≤ u+v
    · refine ⟨⟨28,28⟩,by decide,?_⟩
      have h := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ (28:ℕ) by omega) slope
      dsimp only
      linear_combination hj + h
    · refine ⟨⟨1,1⟩,by decide,?_⟩
      have h := mul_le_mul_of_nonpos_left (show ((1:ℕ):ℤ) ≤ i by omega) (show u+v ≤ 0 by omega)
      dsimp only
      linear_combination hj + h

theorem affine_old (cs : List Layers.Fee) :
    ∃ u v : ℤ, ∀ b : Branch, Layers.targets b cs = u*b.light + v*b.broad := by
  induction cs with
  | nil => exact ⟨0,0,by simp [Layers.targets]⟩
  | cons c cs ih =>
    obtain ⟨u,v,h⟩ := ih
    let r := (c.rate:ℤ)*Layers.coeff c.test
    refine ⟨u + (if c.wide then 0 else r),v + (if c.wide then r else 0),fun b => ?_⟩
    simp only [Layers.targets,List.map_cons,List.sum_cons,Layers.target,Branch.count,r] at h ⊢
    rw [h]
    cases c.wide <;> simp <;> ring

theorem affine_new (cs : List Fee) :
    ∃ u v : ℤ, ∀ b : Branch, targets b cs = u*b.light + v*b.broad := by
  induction cs with
  | nil => exact ⟨0,0,by simp [targets]⟩
  | cons c cs ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨u + (c.rate:ℤ)*target ⟨1,0⟩ c.test,v + (c.rate:ℤ)*target ⟨0,1⟩ c.test,fun b => ?_⟩
    simp only [targets,List.map_cons,List.sum_cons] at h ⊢
    rw [h]
    cases c.test with
    | trigger w t => cases w <;> simp [target,Branch.count] <;> ring
    | mass w => cases w <;> simp [target,Branch.count] <;> ring
    | _ => simp [target] <;> ring

theorem fits_vertex {b : Branch} {p : Model} {a : Offer} {w : Prices} {s k : ℕ}
    {m : ℤ} {l : Bounds} (ok : region b) (fit : Fits b p a w s k m l) :
    ∃ c ∈ vertices, Fits c p a w s k m l := by
  obtain ⟨u,v,old⟩ := affine_old w.base.fees
  obtain ⟨r,t,new⟩ := affine_new w.fees
  obtain ⟨c,hc,le⟩ := vertex_max ok (u+r) (v+t)
  have pos : region c = true := by
    have hh : vertices.all region = true := by decide
    exact List.all_eq_true.mp hh c hc
  have nz (z : Branch) (hz : region z) (wide : Bool) : z.count wide ≠ 0 := by
    have := of_decide_eq_true hz
    cases wide <;> simp [Branch.count] <;> omega
  have eq : bonuses c w.fees = bonuses b w.fees := by
    funext x d u
    unfold bonuses
    congr 1
    apply List.map_congr_left
    intro f _
    cases f.test <;> simp [gain,nz b ok,nz c pos]
  refine ⟨c,hc,⟨⟨fit.off,fit.stay,fit.pre,fit.last,fit.idle,?_,?_⟩,fit.funded⟩⟩
  · have h := fit.pair
    dsimp only [Prices.rule,Prices.combine,Layers.Prices.combine] at h ⊢
    rw [eq]
    exact h
  · apply lt_of_lt_of_le fit.strict
    dsimp only [Prices.rule,Prices.combine,Layers.Prices.combine]
    rw [old,old,new,new]
    linear_combination le

#print axioms segment
#print axioms affine_old
#print axioms affine_new
#print axioms vertex_max
#print axioms fits_vertex
end Erdos151.PriceCheck.Paired.Live.Shared
