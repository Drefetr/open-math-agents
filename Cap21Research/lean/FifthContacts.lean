import FifthPrices

/-! Exact meaning of the bare-loss test. There are ten possible bare
    edges among five distinct vertices. Each spends one unit at each
    endpoint and contributes one loss at its later endpoint. -/
namespace Erdos151.PriceCheck.Paired.Live.Fifth
open Erdos151.GeneralLower.PaidDeletion.DirectBand Second

def Bit (i : ℤ) := 0 ≤ i ∧ i ≤ 1

/-- Variables in order of later endpoint, then earlier endpoint. -/
def pattern (z : CutRow) (v w t r : State) : Prop :=
  ∃ u i j p q k a b c d : ℤ,
    Bit u ∧ Bit i ∧ Bit j ∧ Bit p ∧ Bit q ∧ Bit k ∧ Bit a ∧ Bit b ∧ Bit c ∧ Bit d ∧
    (v.x.b:ℤ) - v.B = u ∧ (w.x.b:ℤ) - w.B = i+j ∧
    (t.x.b:ℤ) - t.B = p+q+k ∧ (r.x.b:ℤ) - r.B = a+b+c+d ∧
    u+i+p+a ≤ z.a ∧ u+j+q+b ≤ v.x.a ∧ i+j+k+c ≤ w.x.a ∧
    p+q+k+d ≤ t.x.a ∧ a+b+c+d ≤ r.x.a

private theorem peel {a b n : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (h : n ≤ a+b) : ∃ x, 0 ≤ x ∧ x ≤ a ∧ 0 ≤ n-x ∧ n-x ≤ b :=
  ⟨min n a,by omega,by omega,by omega,by omega⟩

private theorem allocate {x y z w n : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hn : 0 ≤ n)
    (h : n ≤ min 1 x + min 1 y + min 1 z + min 1 w) :
    ∃ a b c d, Bit a ∧ Bit b ∧ Bit c ∧ Bit d ∧ n = a+b+c+d ∧
      a ≤ x ∧ b ≤ y ∧ c ≤ z ∧ d ≤ w := by
  have X := le_min (show (0:ℤ) ≤ 1 by decide) hx
  have Y := le_min (show (0:ℤ) ≤ 1 by decide) hy
  have Z := le_min (show (0:ℤ) ≤ 1 by decide) hz
  have W := le_min (show (0:ℤ) ≤ 1 by decide) hw
  rw [add_assoc,add_assoc] at h
  obtain ⟨a,la,ua,na,ha⟩ := peel X (add_nonneg Y (add_nonneg Z W)) hn h
  obtain ⟨b,lb,ub,nb,hb⟩ := peel Y (add_nonneg Z W) na ha
  obtain ⟨c,lc,uc,nc,hc⟩ := peel Z W nb hb
  simp only [le_min_iff] at ua ub uc hc
  exact ⟨a,b,c,n-a-b-c,⟨la,ua.1⟩,⟨lb,ub.1⟩,⟨lc,uc.1⟩,⟨nc,hc.1⟩,
    by ring,ua.2,ub.2,uc.2,hc.2⟩

private theorem Bit.index {x : ℤ} (h : Bit x) : ∃ i : Fin 2, (i.val:ℤ) = x :=
  ⟨⟨x.toNat,by unfold Bit at h; omega⟩,Int.toNat_of_nonneg h.1⟩

variable {z : CutRow} {v w t r : State}

theorem pattern_iff :
    (r.score ≤ t.score ∧ pattern z v w t r) ↔
    (v.B ≤ v.x.b ∧ (v.x.b:ℤ) ≤ v.B+1 ∧ r.B ≤ r.x.b ∧
      (r.x.b:ℤ) ≤ r.B+r.x.a ∧ compatible z v w t r) := by
  constructor
  · rintro ⟨order,u,i,j,p,q,k,a,b,c,d,hu,hi,hj,hp,hq,hk,ha,hb,hc,hd,h₂,h₃,h₄,h₅,A,B,C,D,E⟩
    obtain ⟨I,eI⟩ := hi.index
    obtain ⟨P,eP⟩ := hp.index
    obtain ⟨Q,eQ⟩ := hq.index
    unfold Bit at *
    refine ⟨by omega,by omega,by omega,by omega,order,I,P,Q,?_⟩
    dsimp only [contacts]
    rw [eI,eP,eQ]
    simp only [add_min,min_add,le_min_iff]
    omega
  · rintro ⟨lv,hv,lr,hr,order,i,p,q,h⟩
    dsimp only [contacts] at h
    obtain ⟨lj,hj,lk,hk,A,B,C,D,cost⟩ := h
    rw [add_assoc r.B,add_assoc r.B,add_assoc r.B,← sub_le_iff_le_add'] at cost
    obtain ⟨a,b,c,d,ha,hb,hc,hd,eq,ax,bx,cx,dx⟩ :=
      allocate A B C D (sub_nonneg.mpr lr) cost
    refine ⟨order, (v.x.b:ℤ)-v.B, i.val, (w.x.b:ℤ)-w.B-i.val, p.val, q.val,
      (t.x.b:ℤ)-t.B-p.val-q.val, a,b,c,d,?_,?_,⟨lj,hj⟩,?_,?_,⟨lk,hk⟩,
      ha,hb,hc,hd,rfl,?_,?_,eq,?_,?_,?_,?_,?_⟩ <;> (try unfold Bit) <;> omega

theorem pattern_of_candidates {p : Model} {m : ℤ} (a : Second.Candidate p m z v)
    (b : Candidate p m z v w t r) : pattern z v w t r := by
  obtain ⟨_,_,_,_,_,_,vhi,_,vstep⟩ := a
  obtain ⟨_,_,_,_,_,rlo,rhi,_,rstep⟩ := b
  refine (pattern_iff.mpr ⟨vhi,vstep.1,rhi,?_,rstep⟩).2
  unfold CutRow.h at rlo
  omega

#print axioms pattern_iff
#print axioms pattern_of_candidates
end Erdos151.PriceCheck.Paired.Live.Fifth
