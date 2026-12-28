import SixthPrices

/-! Exact meaning of the bare-loss test. There are fifteen possible bare
    edges among six distinct vertices. Each spends one unit at each
    endpoint and contributes one loss at its later endpoint. -/
namespace Erdos151.PriceCheck.Paired.Live.Sixth
open Erdos151.GeneralLower.PaidDeletion.DirectBand Second

def Bit (i : ℤ) := 0 ≤ i ∧ i ≤ 1

/-- Variables in order of later endpoint, then earlier endpoint. -/
def pattern (z : CutRow) (v w t r y : State) : Prop :=
  ∃ u i j p q k a b c d e f g h l : ℤ,
    Bit u ∧ Bit i ∧ Bit j ∧ Bit p ∧ Bit q ∧ Bit k ∧ Bit a ∧ Bit b ∧ Bit c ∧ Bit d ∧
    Bit e ∧ Bit f ∧ Bit g ∧ Bit h ∧ Bit l ∧
    (v.x.b:ℤ) - v.B = u ∧ (w.x.b:ℤ) - w.B = i+j ∧
    (t.x.b:ℤ) - t.B = p+q+k ∧ (r.x.b:ℤ) - r.B = a+b+c+d ∧
    (y.x.b:ℤ) - y.B = e+f+g+h+l ∧
    u+i+p+a+e ≤ z.a ∧ u+j+q+b+f ≤ v.x.a ∧ i+j+k+c+g ≤ w.x.a ∧
    p+q+k+d+h ≤ t.x.a ∧ a+b+c+d+l ≤ r.x.a ∧ e+f+g+h+l ≤ y.x.a

private theorem peel {a b n : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (h : n ≤ a+b) : ∃ x, 0 ≤ x ∧ x ≤ a ∧ 0 ≤ n-x ∧ n-x ≤ b :=
  ⟨min n a,by omega,by omega,by omega,by omega⟩

private theorem allocate {x y z w v n : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v) (hn : 0 ≤ n)
    (h : n ≤ min 1 x + min 1 y + min 1 z + min 1 w + min 1 v) :
    ∃ a b c d e, Bit a ∧ Bit b ∧ Bit c ∧ Bit d ∧ Bit e ∧ n = a+b+c+d+e ∧
      a ≤ x ∧ b ≤ y ∧ c ≤ z ∧ d ≤ w ∧ e ≤ v := by
  have X := le_min (show (0:ℤ) ≤ 1 by decide) hx
  have Y := le_min (show (0:ℤ) ≤ 1 by decide) hy
  have Z := le_min (show (0:ℤ) ≤ 1 by decide) hz
  have W := le_min (show (0:ℤ) ≤ 1 by decide) hw
  have V := le_min (show (0:ℤ) ≤ 1 by decide) hv
  simp only [add_assoc] at h
  obtain ⟨a,la,ua,na,ha⟩ := peel X (add_nonneg Y (add_nonneg Z (add_nonneg W V))) hn h
  obtain ⟨b,lb,ub,nb,hb⟩ := peel Y (add_nonneg Z (add_nonneg W V)) na ha
  obtain ⟨c,lc,uc,nc,hc⟩ := peel Z (add_nonneg W V) nb hb
  obtain ⟨d,ld,ud,nd,hd⟩ := peel W V nc hc
  simp only [le_min_iff] at ua ub uc ud hd
  exact ⟨a,b,c,d,n-a-b-c-d,⟨la,ua.1⟩,⟨lb,ub.1⟩,⟨lc,uc.1⟩,⟨ld,ud.1⟩,⟨nd,hd.1⟩,
    by ring,ua.2,ub.2,uc.2,ud.2,hd.2⟩

private theorem Bit.index {x : ℤ} (h : Bit x) : ∃ i : Fin 2, (i.val:ℤ) = x :=
  ⟨⟨x.toNat,by unfold Bit at h; omega⟩,Int.toNat_of_nonneg h.1⟩

variable {z : CutRow} {v w t r y : State}

set_option maxHeartbeats 2000000
theorem pattern_iff :
    (y.score ≤ r.score ∧ pattern z v w t r y) ↔
    (v.B ≤ v.x.b ∧ (v.x.b:ℤ) ≤ v.B+1 ∧ y.B ≤ y.x.b ∧
      (y.x.b:ℤ) ≤ y.B+y.x.a ∧ compatible z v w t r y) := by
  constructor
  · rintro ⟨order,u,i,j,p,q,k,a,b,c,d,e,f,g,h,l,hu,hi,hj,hp,hq,hk,ha,hb,hc,hd,he,hf,hg,hh,hl,
      h₂,h₃,h₄,h₅,h₆,A,B,C,D,E,F⟩
    obtain ⟨I,eI⟩ := hi.index
    obtain ⟨P,eP⟩ := hp.index
    obtain ⟨Q,eQ⟩ := hq.index
    obtain ⟨U,eU⟩ := ha.index
    obtain ⟨V,eV⟩ := hb.index
    obtain ⟨W,eW⟩ := hc.index
    unfold Bit at *
    refine ⟨by omega,by omega,by omega,by omega,order,I,P,Q,U,V,W,?_⟩
    dsimp only [contacts]
    rw [eI,eP,eQ,eU,eV,eW]
    simp only [add_min,min_add,le_min_iff]
    omega
  · rintro ⟨lv,hv,lr,hr,order,i,p,q,a,b,c,h⟩
    dsimp only [contacts] at h
    obtain ⟨lj,hj,lk,hk,ld,hd,A,B,C,D,E,cost⟩ := h
    rw [add_assoc y.B,add_assoc y.B,add_assoc y.B,add_assoc y.B,← sub_le_iff_le_add'] at cost
    obtain ⟨e,f,g,h,l,he,hf,hg,hh,hl,eq,ax,bx,cx,dx,ex⟩ :=
      allocate A B C D E (sub_nonneg.mpr lr) cost
    refine ⟨order, (v.x.b:ℤ)-v.B, i.val, (w.x.b:ℤ)-w.B-i.val, p.val, q.val,
      (t.x.b:ℤ)-t.B-p.val-q.val, a.val,b.val,c.val,(r.x.b:ℤ)-r.B-a.val-b.val-c.val,e,f,g,h,l,
      ?_,?_,⟨lj,hj⟩,?_,?_,⟨lk,hk⟩,?_,?_,?_,⟨ld,hd⟩,he,hf,hg,hh,hl,
      rfl,?_,?_,?_,eq,?_,?_,?_,?_,?_,?_⟩ <;> (try unfold Bit) <;> omega

theorem pattern_of_candidates {p : Model} {m : ℤ} (a : Second.Candidate p m z v)
    (b : Candidate p m z v w t r y) : pattern z v w t r y := by
  obtain ⟨_,_,_,_,_,_,vhi,_,vstep⟩ := a
  obtain ⟨_,_,_,_,_,rlo,rhi,_,rstep⟩ := b
  refine (pattern_iff.mpr ⟨vhi,vstep.1,rhi,?_,rstep⟩).2
  unfold CutRow.h at rlo
  omega

#print axioms pattern_iff
#print axioms pattern_of_candidates
end Erdos151.PriceCheck.Paired.Live.Sixth
