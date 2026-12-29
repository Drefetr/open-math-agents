import Assembly76
import Pattern71

/-! A prescribed signed graph can be planted on the old labels of hosts with
arbitrarily high edit cost. Both signs of every terminal signing are covered. -/
namespace Price58.R6
open Sum Finset Walk Contracts
noncomputable section

namespace Plant77
variable {h : ℕ} {W : Type} [Fintype W] [DecidableEq W] (C : CoreKit h) (H : Graph W)

def split : ((C.M ⊕ W) ⊕ Fin 3) → ((C.M ⊕ Fin 3) ⊕ W)
  | inl (inl x) => inl (inl x)
  | inl (inr w) => inr w
  | inr a => inl (inr a)

def rel : ((C.M ⊕ Fin 3) ⊕ W) → ((C.M ⊕ Fin 3) ⊕ W) → Prop
  | inl x, inl y => C.Q.adj x y
  | inr u, inr v => H.adj u v
  | _, _ => False

def graph : Graph ((C.M ⊕ W) ⊕ Fin 3) where
  adj x y := rel C H (split C x) (split C y)
  symm := by
    intro x y
    cases split C x <;> cases split C y
    · exact C.Q.symm
    · exact id
    · exact id
    · exact H.symm
  loop := by
    intro x
    cases split C x with
    | inl a => exact C.Q.loop a
    | inr w => exact H.loop w

omit [DecidableEq W] in
theorem four (k : FourFreeOn H univ) : FourFreeOn (graph C H) univ := by
  have aux (x y z w) : rel C H x y → rel C H x z → rel C H x w →
      rel C H y z → rel C H y w → ¬ rel C H z w := by
    cases x <;> cases y <;> cases z <;> cases w <;> simp only [rel] <;> intro a b c d e f <;>
      first
      | contradiction
      | exact C.four _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) a b c d e f
      | exact k _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) a b c d e f
  exact fun x _ y _ z _ w _ => aux (split C x) (split C y) (split C z) (split C w)

def joinColour (t : Paint72 H) : C.M ⊕ W → C.M ⊕ W → Bool
  | inl x, inl y => C.start.c x y
  | inr u, inr v => t.c u v
  | _, _ => false

def sign (t : Paint72 H) : Signing (graph C H) where
  c := joinColour C H t
  sym := by
    rintro (x|u) (y|v)
    · exact C.start.sym x y
    · rfl
    · rfl
    · exact t.sym u v
  good := by
    rintro (x|u) (y|v) (z|w)
    · exact C.start.good x y z
    · exact fun _ e => False.elim e
    · exact fun e => False.elim e
    · exact fun e => False.elim e
    · exact fun e => False.elim e
    · exact fun e => False.elim e
    · exact fun _ e => False.elim e
    · exact t.good u v w

def link : C.M ⊕ W → C.M ⊕ W → Prop
  | inl x, inl y => C.link x y
  | _, _ => False

def send : ∀ x y, link (W := W) C x y → Senders (graph C H).oldPart x y h
  | inl x, inl y, p => mapSenders (H := C.Q.oldPart) (K := (graph C H).oldPart)
      ⟨inl, inl_injective⟩ (fun _ _ e => e) (C.signals.copies x y p)
  | inl _, inr _, p => False.elim p
  | inr _, _, p => False.elim p

def signals : Signals (graph C H) h (link C) where
  copies := send C H
  label a i := inl (C.signals.label a i)
  inj a := inl_injective.comp (C.signals.inj a)
  exact_rim := by
    rintro a (x|u) (y|v)
    · simpa only [SamePair, Sum.inl.injEq] using
        (show rim (graph C H) a (inl x) (inl y) ↔ _ from C.signals.exact_rim a x y)
    all_goals simp [rim,graph,rel,split,SamePair]
  covered := by
    rintro a (x|u) (y|v) e
    · exact C.signals.covered a x y e
    · exact False.elim e.2.1
    · exact False.elim e.1
    · exact False.elim e.1
  actual := by
    rintro (x|u) (y|v) p
    · exact C.signals.actual x y p
    all_goals exact False.elim p
  u := inl C.signals.u
  v := inl C.signals.v
  reference := by
    intro a i p
    obtain ⟨e,f,g⟩ := C.signals.reference a i p
    exact ⟨congrArg inl e,congrArg inl f,g⟩

def kit (k : FourFreeOn H univ) (t : Paint72 H) : CoreKit h where
  M := C.M ⊕ W
  Q := graph C H
  four := four C H k
  free := by
    rintro (x|a) hx (y|b) hy
    · exact False.elim (left_old x hx)
    · exact False.elim (left_old x hx)
    · exact False.elim (left_old y hy)
    · exact C.free _ (right_root a) _ (right_root b)
  triangle := by
    obtain ⟨x,y,z,a,b,c⟩ := C.triangle
    let f : C.M ⊕ Fin 3 → (C.M ⊕ W) ⊕ Fin 3 := Sum.map inl id
    have ind (u v) : C.Q.adj u v → (graph C H).adj (f u) (f v) := by
      cases u <;> cases v <;> exact id
    exact ⟨f x,f y,f z,ind _ _ a,ind _ _ b,ind _ _ c⟩
  start := sign C H t
  link := link C
  signals := signals C H

include C in
theorem attach (k : FourFreeOn H univ) (t : Paint72 H) (pos : 0 < h)
    {V : Type} [Fintype V] [DecidableEq V] (D : Design V h) (rank : Ranked D) :
    ∃ m₀, ∀ m ≥ m₀, ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U)
        (G : Graph (U ⊕ Fin 3)) (e : W ↪ U),
      Target G (D.S.card * m) h D.S.card ∧
      (∀ x y, G.oldPart.adj (e x) (e y) ↔ H.adj x y) ∧
      (∀ z : Paint72 H, ∃ s : Signing G, ∀ x y, s.c (e x) (e y) = z.c x y) := by
  let A := kit C H k t
  obtain ⟨T,fin,dec,⟨K⟩⟩ := leaves76 A
  obtain ⟨L,span⟩ := spanning_layer A K
  let plan : Outer75.Plan V h := ⟨D,A,L⟩
  refine ⟨plan.threshold,fun m hm => ?_⟩
  let F : OuterFrame D L m := plan.frame m hm span
  let i : W ↪ A.M := ⟨inr,inr_injective⟩
  refine ⟨F.U,F.fin,F.dec,F.G,i.trans F.f,F.target pos rank,?_,?_⟩
  · intro x y
    exact (F.induced (inl (i x)) (inl (i y))).symm
  · intro z
    let u : Signing A.Q := sign C H z
    exact ⟨extendSigning F.f F.induced F.only u,fun x y =>
      extendSigning_apply F.f F.induced F.only u (i x) (i y)⟩

end Plant77

variable {X : Type} {J : Graph X} {c : Paint72 J}

/-- Treat the whole extension as one sender for a chosen edge. -/
theorem Pattern71.common (P : Pattern71 c 4) (x y : X) (a : J.adj x y) :
    ∃ w, P.H.adj w (P.emb x) ∧ P.H.adj w (P.emb y) := by
  have far (u : X) (b : Bool) : P.emb u ≠ P.ref b ∧ ¬ P.H.adj (P.emb u) (P.ref b) := by
    have l := P.low u
    have r := P.high b
    constructor
    · intro eq
      rw [eq] at l
      omega
    · intro e
      have := P.step _ _ e
      omega
  let S : Senders P.H (P.emb x) (P.emb y) 1 := {
    a := P.ref false
    b := P.ref true
    same := c.c x y
    edge := (P.induced x y).mpr a
    copy := fun _ => P.H
    sub := fun _ _ _ e => e
    first := fun _ => (P.induced x y).mpr a
    second := fun _ => P.edge
    separation := by
      rintro _ _ _ (rfl | rfl) (rfl | rfl) <;> exact far _ _
    apart := fun i j ne => False.elim (ne (Subsingleton.elim i j))
    forces := by
      intro _ d sym good
      have eq := P.read ⟨d,sym,good⟩ x y a
      change d (P.emb x) (P.emb y) = if d (P.ref false) (P.ref true) then c.c x y else !(c.c x y) at eq
      rw [eq]
      cases d (P.ref false) (P.ref true) <;> cases c.c x y <;> decide
  }
  obtain ⟨t,_,_⟩ := P.extend true
  obtain ⟨Z,n,all⟩ := S.centres t.c t.sym t.good
  obtain ⟨w,hw⟩ := card_pos.mp n
  exact ⟨w,P.H.symm (all w hw).1,P.H.symm (all w hw).2.1⟩

/-- A single induced placement before the signing is chosen. The pair of
terminal sides there has the prescribed two exclusive edge colours, up to
one global inversion, and both orientations actually extend. -/
def Planted {U : Type} (G : Graph (U ⊕ Fin 3)) (e : X ↪ U) (paint : Paint72 J) : Prop :=
  (∀ x y, G.oldPart.adj (e x) (e y) ↔ J.adj x y) ∧
  (∀ x y, J.adj x y → Marked G (inl (e x)) (inl (e y))) ∧
  (∀ s : Signing G, ∃ b : Bool, ∀ x y, J.adj x y →
    s.c (e x) (e y) = if b then paint.c x y else !(paint.c x y)) ∧
  (∀ b : Bool, ∃ s : Signing G, ∀ x y,
    s.c (e x) (e y) = if b then paint.c x y else !(paint.c x y))

theorem patterned_hosts (h : ℕ) (pos : 0 < h) :
    ∃ r, h < r ∧ ∀ {W : Type} [Fintype W] [DecidableEq W] {H : Graph W},
      FourFreeOn H univ → ∀ t : Paint72 H, ∃ m₀, ∀ m ≥ m₀,
      ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : Graph (U ⊕ Fin 3)) (e : W ↪ U),
        Target G (r*m) h r ∧ Planted G e t := by
  obtain ⟨k,_,D,_,rank⟩ := unbounded_design h
  refine ⟨D.S.card,D.large,?_⟩
  intro W fin dec H free t
  let P := pattern71 free t 4
  obtain ⟨s,_,_⟩ := P.extend true
  obtain ⟨m₀,build⟩ := Plant77.attach (core72 h pos) P.H P.four s pos D rank
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨U,_,_,G,e,target,ind,lift⟩ := build m hm
  refine ⟨U,_,_,G,P.emb.trans e,target,?_,?_,?_,?_⟩
  · exact fun x y => (ind _ _).trans (P.induced x y)
  · intro x y a
    obtain ⟨w,wx,wy⟩ := P.common x y a
    exact ⟨(ind _ _).mpr ((P.induced x y).mpr a),inl (e w),(ind _ _).mpr wx,(ind _ _).mpr wy⟩
  · intro u
    let v : Paint72 P.H := ⟨fun x y => u.c (e x) (e y),fun _ _ => u.sym _ _,
      fun x y z a b d => u.good _ _ _ ((ind x y).mpr a) ((ind y z).mpr b) ((ind z x).mpr d)⟩
    exact ⟨v.c (P.ref false) (P.ref true),P.read v⟩
  · intro b
    obtain ⟨v,_,eq⟩ := P.extend b
    obtain ⟨u,col⟩ := lift v
    exact ⟨u,fun x y => (col _ _).trans (eq x y)⟩

end
end Price58.R6
