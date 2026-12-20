import order67_lean.master.LateQuad

/-! Complete the common core first. Carve two independent upper graphs
until each new neighbourhood is triangle-free and misses the neighbours
of its bare mate. Their intersection still contains the real core. -/
namespace Erdos151.Order67.Master.Region14.Quad
open Reduction Exterior41 Weighted27

def Core (e : Ends) : Part := fun i => i ≠ e.y ∧ i ≠ e.w

def Bound (e : Ends) (P : Net) := ∀ i j, P.adj i j → Core e i ∧ Core e j

def Apex (e : Ends) (W : Net) (v : Pt) : Part := fun i => Core e i ∧ W.adj v i

def Max (P : Net → Prop) (X : Net) := P X ∧ ∀ Y, P Y → Sub X Y → Sub Y X

def Parent (e : Ends) (P : Net) := Bound e P ∧ K4Free P

def Carved (P : Net) (x : Pt) (S : Part) (A : Net) :=
  Sub A P ∧ (∀ i, S i → ¬ A.adj i x) ∧ TF A S

structure Combined (e : Ends) (P A B W : Net) : Prop where
  outer : Max (Parent e) P
  first : Max (Carved P e.x (Apex e W e.y)) A
  second : Max (Carved P e.z (Apex e W e.w)) B
  meet : ∀ i j, Core e i → Core e j → (W.adj i j ↔ A.adj i j ∧ B.adj i j)
  ax : W.adj e.x e.y
  az : W.adj e.z e.w
  left : count (W.adj e.y) ≤ 7
  right : count (W.adj e.w) ≤ 7
  cross : W.adj e.y e.w → ¬ W.adj e.z e.y ∧ ¬ W.adj e.x e.w
  cap : Cap e W

variable {e : Ends} {H P A B : Net}

theorem maximize {q : Net → Prop} (b : q H) : ∃ X, Sub H X ∧ Max q X := by
  obtain ⟨Y,⟨s,h⟩,best⟩ := minimise (fun Y : Net => pairs fun i j => ¬ Y.adj i j)
    (fun Y => Sub H Y ∧ q Y) H ⟨fun _ _ a => a,b⟩
  refine ⟨Y,s,h,?_⟩
  intro Z f t i j z
  apply Classical.byContradiction
  intro no
  exact best Z ⟨s.trans t,f⟩ (pairs_lt (fun _ _ miss w => miss (t w)) no (fun g => g z))

def inner (e : Ends) (H : Net) : Net where
  adj i j := H.adj i j ∧ Core e i ∧ Core e j
  symm := fun h => ⟨H.symm h.1,h.2.2,h.2.1⟩
  loopless := fun _ h => H.loopless _ h.1

def merge (H A B : Net) : Net where
  adj i j := H.adj i j ∨ A.adj i j ∧ B.adj i j
  symm := fun h => h.imp (fun z => H.symm z) (fun z => ⟨A.symm z.1,B.symm z.2⟩)
  loopless := fun i h => h.elim (H.loopless i) (fun t => A.loopless i t.1)

theorem Real.carve (h : Real e H) (s : Sub (inner e H) P) {x y : Pt}
    (b : ¬ Common H x y) : Carved P x (Apex e H y) (inner e H) := by
  refine ⟨s,fun i a d => b ⟨i,d.1,H.symm a.2⟩,?_⟩
  intro i j k a c d t
  exact h.k y i j k a.2 c.2 d.2 ⟨t.1.1,t.2.1.1,t.2.2.1⟩

theorem Real.combine (h : Real e H) :
    ∃ P A B W, Combined e P A B W ∧ Sub H W := by
  have parent : Parent e (inner e H) :=
    ⟨fun _ _ t => t.2,h.k.mono fun _ _ t => t.1⟩
  obtain ⟨P,s,m⟩ := maximize parent
  obtain ⟨A,sa,ma⟩ := maximize (h.carve s h.bx)
  obtain ⟨B,sb,mb⟩ := maximize (h.carve s h.bz)
  let W := merge H A B
  have sub : Sub H W := fun _ _ t => .inl t
  have same (i) (out : ¬ Core e i) : W.adj i = H.adj i := by
    funext j
    exact propext ⟨fun t => t.resolve_right fun z => out (m.1.1 i j (ma.1.1 z.1)).1,
      fun z => sub z⟩
  have l := same e.y (fun t => t.1 rfl)
  have r := same e.w (fun t => t.2 rfl)
  refine ⟨P,A,B,W,⟨m,?_,?_,?_,sub h.ax,sub h.az,?_,?_,?_,?_⟩,sub⟩
  · unfold Apex
    rw [l]
    exact ma
  · unfold Apex
    rw [r]
    exact mb
  · intro i j v u
    exact ⟨fun t => t.elim (fun z => ⟨sa ⟨z,v,u⟩,sb ⟨z,v,u⟩⟩) id,Or.inr⟩
  · rw [l]
    exact h.limit _
  · rw [r]
    exact h.limit _
  · intro yw
    rw [l] at yw
    refine ⟨fun t => h.bz ⟨e.y,?_,yw⟩,fun t => h.bx ⟨e.w,?_,H.symm yw⟩⟩
    · rw [← l]
      exact W.symm t
    rw [← r]
    exact W.symm t
  exact fun S c tf => h.cap S c fun i j k x y z t => tf i j k x y z (t.mono sub)

end Erdos151.Order67.Master.Region14.Quad
