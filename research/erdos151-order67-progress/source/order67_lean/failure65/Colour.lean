import order67_lean.failure65.Five
import order67_lean.failure65.Shapes

/-! Recolour the four-edge boundary. The two centres b,d receive 0,2
and the rest of X receives 1. Outside, each colour encodes a single
edge seen by the vertex. Colours 2 and 0 require a missed centre. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

variable {K : Host} {X : Set67} {a b c d e : V}

/-- The labels at b may be exchanged. Reserve r and e for rows seeing
both centres. The other two labels use a colour from the opposite centre. -/
private theorem by_labels (h4 : K4Free K) (tf : NoTriangle K X)
    (seen : ∀ v, support K v → ¬ X v → ∃ i j,
      X i ∧ X j ∧ K.adj i j ∧ K.adj v i ∧ K.adj v j)
    (sh : Shape K X a b c d e)
    (l r : V) (bl : K.adj b l) (br : K.adj b r)
    (orderLR : ∀ v, K.adj v a ∨ K.adj v c → K.adj v l ∨ K.adj v r)
    (reserve : ∀ v, ¬ X v → K.adj v b → K.adj v d → K.adj v l →
      K.adj v r ∨ K.adj v e) : Blue K X := by
  let valid (v : V) (t : Fin 5) :=
    (t = 2 ∧ K.adj v b ∧ K.adj v l ∧ ¬ K.adj v d) ∨
    (t = 3 ∧ K.adj v b ∧ K.adj v r) ∨
    (t = 0 ∧ K.adj v d ∧ K.adj v c ∧ ¬ K.adj v b) ∨
    (t = 4 ∧ K.adj v d ∧ K.adj v e)
  have pick (v) : ∃ t, support K v → ¬ X v → valid v t := by
    by_cases row : support K v ∧ ¬ X v
    case neg => exact ⟨1,fun hv nv => (row ⟨hv,nv⟩).elim⟩
    have atB (vb : K.adj v b) (hit : K.adj v a ∨ K.adj v c) :
        ∃ t, support K v → ¬ X v → valid v t := by
      rcases orderLR v hit with vl | vr
      · by_cases vd : K.adj v d
        · rcases reserve v row.2 vb vd vl with vr | ve
          · exact ⟨3,fun _ _ => .inr (.inl ⟨rfl,vb,vr⟩)⟩
          · exact ⟨4,fun _ _ => .inr (.inr (.inr ⟨rfl,vd,ve⟩))⟩
        · exact ⟨2,fun _ _ => .inl ⟨rfl,vb,vl,vd⟩⟩
      · exact ⟨3,fun _ _ => .inr (.inl ⟨rfl,vb,vr⟩)⟩
    have atD (vd : K.adj v d) (vc : K.adj v c) :
        ∃ t, support K v → ¬ X v → valid v t := by
      by_cases vb : K.adj v b
      · exact atB vb (.inr vc)
      · exact ⟨0,fun _ _ => .inr (.inr (.inl ⟨rfl,vd,vc,vb⟩))⟩
    obtain ⟨i,j,xi,xj,ij,vi,vj⟩ := seen v row.1 row.2
    rcases sh.cover i j xi xj ij with h | h | h | h <;>
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact atB vj (.inl vi)
    · exact atB vi (.inl vj)
    · exact atB vi (.inr vj)
    · exact atB vj (.inr vi)
    · exact atD vj vi
    · exact atD vi vj
    · exact ⟨4,fun _ _ => .inr (.inr (.inr ⟨rfl,vi,vj⟩))⟩
    · exact ⟨4,fun _ _ => .inr (.inr (.inr ⟨rfl,vj,vi⟩))⟩
  let f (v : V) : Fin 5 :=
    if X v then (if v = b then 0 else if v = d then 2 else 1)
    else Classical.choose (pick v)
  have outside (v) (hv : support K v) (nv : ¬ X v) : valid v (f v) := by
    simp only [f,if_neg nv]
    exact Classical.choose_spec (pick v) hv nv
  have apart (v w) (vw : K.adj v w) (t : Fin 5)
      (h : valid v t) (g : valid w t) : False := by
    rcases h with ⟨rfl,hb,hl,_⟩ | ⟨rfl,hb,hr⟩ | ⟨rfl,hd,hc,_⟩ | ⟨rfl,hd,he⟩ <;>
      rcases g with ⟨q,gb,gl,_⟩ | ⟨q,gb,gr⟩ | ⟨q,gd,gc,_⟩ | ⟨q,gd,ge⟩ <;>
      try contradiction
    · exact label_independent h4 bl hb hl gb gl vw
    · exact label_independent h4 br hb hr gb gr vw
    · exact label_independent h4 (K.symm sh.cd) hd hc gd gc vw
    · exact label_independent h4 sh.de hd he gd ge vw
  have cross (v i) (vi : K.adj v i) (nv : ¬ X v) (xi : X i) : f v ≠ f i := by
    have ok := outside v ⟨i,vi⟩ nv
    intro eq
    rw [eq] at ok
    by_cases ib : i = b
    · subst i
      simp [valid,f,sh.xb,vi] at ok
    by_cases id : i = d
    · subst i
      simp [valid,f,sh.xd,ib,vi] at ok
    simp [valid,f,xi,ib,id] at ok
  have ad : a ≠ d := fun h => tf b c d sh.xb sh.xc sh.xd ⟨sh.bc,sh.cd,h ▸ sh.ab⟩
  have eb : e ≠ b := fun h => tf b c d sh.xb sh.xc sh.xd ⟨sh.bc,sh.cd,h ▸ sh.de⟩
  have ne {x y} (xy : K.adj x y) : x ≠ y := fun h => K.loopless y (h ▸ xy)
  have fa : f a = 1 := by simp [f,sh.xa,ne sh.ab,ad]
  have fb : f b = 0 := by simp [f,sh.xb]
  have fc : f c = 1 := by simp [f,sh.xc,ne (K.symm sh.bc),ne sh.cd]
  have fd : f d = 2 := by simp [f,sh.xd,Ne.symm sh.bd]
  have fe : f e = 1 := by simp [f,sh.xe,eb,ne (K.symm sh.de)]
  have inside (i j) (xi : X i) (xj : X j) (ij : K.adj i j) :
      f i ≠ f j ∧ cycleBlue (f i) (f j) = true := by
    rcases sh.cover i j xi xj ij with h | h | h | h <;>
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [fa,fb,fc,fd,fe] <;> decide
  apply five_blue f _ (fun i j xi xj ij => (inside i j xi xj ij).2)
  intro v w vw
  by_cases xv : X v
  · by_cases xw : X w
    · exact (inside v w xv xw vw).1
    · exact Ne.symm (cross w v (K.symm vw) xw xv)
  by_cases xw : X w
  · exact cross v w vw xv xw
  intro eq
  exact apart v w vw (f w) (eq ▸ outside v ⟨w,vw⟩ xv) (outside w ⟨v,K.symm vw⟩ xw)

/-- On a square, the repeated endpoint is the reserved label at d. -/
theorem square_blue (h4 : K4Free K) (tf : NoTriangle K X)
    (seen : ∀ v, support K v → ¬ X v → ∃ i j,
      X i ∧ X j ∧ K.adj i j ∧ K.adj v i ∧ K.adj v j)
    (sh : Shape K X a b c d a) : Blue K X :=
  by_labels h4 tf seen sh a c (K.symm sh.ab) sh.bc (fun _ h => h)
    (fun _ _ _ _ va => .inr va)

/-- On a path, at most one outside vertex sees both centres. Swap the
two labels through b exactly when that row needs the other label. -/
theorem path_blue (h4 : K4Free K) (tf : NoTriangle K X)
    (seen : ∀ v, support K v → ¬ X v → ∃ i j,
      X i ∧ X j ∧ K.adj i j ∧ K.adj v i ∧ K.adj v j)
    (sh : Shape K X a b c d e)
    (pair : count (fun v => ¬ X v ∧ K.adj v b ∧ K.adj v d) ≤ 1) : Blue K X := by
  by_cases ok : ∀ v, ¬ X v → K.adj v b → K.adj v d → K.adj v a →
      K.adj v c ∨ K.adj v e
  · exact by_labels h4 tf seen sh a c (K.symm sh.ab) sh.bc (fun _ h => h) ok
  obtain ⟨u,g⟩ := Classical.not_forall.mp ok
  obtain ⟨nu,g⟩ := Classical.not_imp.mp g
  obtain ⟨ub,g⟩ := Classical.not_imp.mp g
  obtain ⟨ud,g⟩ := Classical.not_imp.mp g
  obtain ⟨ua,_⟩ := Classical.not_imp.mp g
  apply by_labels h4 tf seen sh c a sh.bc (K.symm sh.ab) (fun _ h => h.symm)
  intro v nv vb vd _
  have eq := one pair (x := u) (y := v) ⟨nu,ub,ud⟩ ⟨nv,vb,vd⟩
  exact .inl (eq ▸ ua)

end Erdos151.Order67.Failure
