import HostPrice

/-!
Transport the old signing and every individual copy through an induced
embedding fixing the roots. Additional edges may be arbitrary bare edges.
The target link is the literal image, with no extra pairs.
-/
namespace Price58.R6
open Finset Sum Walk FiveIndex

variable {U V : Type} {G : Graph (U ⊕ Fin 3)} {K : Graph (V ⊕ Fin 3)}
  {f : U → V} {h : ℕ} {link : U → U → Prop}

def liftedLink (f : U → V) (link : U → U → Prop) (x y : V) : Prop :=
  ∃ u v, f u = x ∧ f v = y ∧ link u v

structure CoreEmbedding (G : Graph (U ⊕ Fin 3)) (K : Graph (V ⊕ Fin 3))
    (f : U → V) : Prop where
  inj : Function.Injective f
  adj : ∀ x y, K.adj (Sum.map f id x) (Sum.map f id y) ↔ G.adj x y
  only : ∀ x y, Marked K (inl x) y → ∃ u, f u = x

namespace CoreEmbedding
variable (e : CoreEmbedding G K f)

include e in
theorem old (x y : U) : K.oldPart.adj (f x) (f y) ↔ G.oldPart.adj x y :=
  e.adj (inl x) (inl y)

include e in
private theorem pull (x y : V ⊕ Fin 3) (m : Marked K x y) :
    ∃ u, Sum.map f id u = x := by
  cases x with
  | inl x =>
    obtain ⟨u,rfl⟩ := e.only _ _ m
    exact ⟨inl u,rfl⟩
  | inr a => exact ⟨inr a,rfl⟩

include e in
theorem marked_iff (x y : U ⊕ Fin 3) :
    Marked K (Sum.map f id x) (Sum.map f id y) ↔ Marked G x y := by
  constructor
  · rintro ⟨xy,z,zx,zy⟩
    obtain ⟨w,rfl⟩ := e.pull z _ ⟨zx,_,K.symm zy,K.symm xy⟩
    exact ⟨(e.adj _ _).mp xy,w,(e.adj _ _).mp zx,(e.adj _ _).mp zy⟩
  · rintro ⟨xy,z,zx,zy⟩
    exact ⟨(e.adj _ _).mpr xy,Sum.map f id z,(e.adj _ _).mpr zx,(e.adj _ _).mpr zy⟩

include e in
theorem bare_iff (x y : U ⊕ Fin 3) :
    Bare K (Sum.map f id x) (Sum.map f id y) ↔ Bare G x y := by
  constructor
  · exact fun b => ⟨(e.adj _ _).mp b.1,fun w =>
      b.2 ((e.marked_iff x y).mpr ⟨(e.adj _ _).mp b.1,w⟩).2⟩
  · exact fun b => ⟨(e.adj _ _).mpr b.1,fun w =>
      b.2 ((e.marked_iff x y).mp ⟨(e.adj _ _).mpr b.1,w⟩).2⟩

include e in
theorem rim_iff (a : Fin 3) (x y : V) :
    rim K a x y ↔ liftedLink f (rim G a) x y := by
  have eq (u v : U) : rim K a (f u) (f v) ↔ rim G a u v :=
    and_congr (e.adj (inr a) (inl u))
      (and_congr (e.adj (inr a) (inl v)) (e.old u v))
  constructor
  · rintro ⟨l,r,xy⟩
    have m : Marked K (inl x) (inl y) := ⟨xy,_,l,r⟩
    obtain ⟨u,rfl⟩ := e.only _ _ m
    obtain ⟨v,rfl⟩ := e.only _ _ m.symm
    exact ⟨u,v,rfl,rfl,(eq _ _).mp ⟨l,r,xy⟩⟩
  · rintro ⟨u,v,rfl,rfl,p⟩
    exact (eq _ _).mpr p

include e in
theorem free (b : G.Free (roots U)) : K.Free (roots V) := by
  rintro (x|a) hx (y|b') hy k
  · exact left_old x hx
  · exact left_old x hx
  · exact left_old y hy
  · exact b _ (right_root a) _ (right_root b') ((e.adj (inr a) (inr b')).mp k)

include e in
theorem four [Fintype U] [Fintype V] (b : FourFreeOn G univ) :
    FourFreeOn K univ := by
  intro x _ y _ z _ w _ xy xz xw yz yw zw
  have m : Marked K x y := ⟨xy,z,K.symm xz,K.symm yz⟩
  have n : Marked K z w := ⟨zw,x,xz,xw⟩
  obtain ⟨a,rfl⟩ := e.pull _ _ m
  obtain ⟨c,rfl⟩ := e.pull _ _ m.symm
  obtain ⟨d,rfl⟩ := e.pull _ _ n
  obtain ⟨g,rfl⟩ := e.pull _ _ n.symm
  exact b a (mem_univ _) c (mem_univ _) d (mem_univ _) g (mem_univ _)
    ((e.adj _ _).mp xy) ((e.adj _ _).mp xz) ((e.adj _ _).mp xw)
    ((e.adj _ _).mp yz) ((e.adj _ _).mp yw) ((e.adj _ _).mp zw)

/-- Assign false off the image. -/
private noncomputable def colour (f : U → V) (s : Signing G) (x y : V) : Bool := by
  classical
  exact decide (∃ u v, f u = x ∧ f v = y ∧ s.c u v = true)

include e in
private theorem read (s : Signing G) (x y : U) : colour f s (f x) (f y) = s.c x y := by
  have eq : (∃ u v, f u = f x ∧ f v = f y ∧ s.c u v = true) ↔ s.c x y = true := by
    constructor
    · rintro ⟨u,v,a,b,p⟩
      rwa [← e.inj a, ← e.inj b]
    · exact fun p => ⟨_,_,rfl,rfl,p⟩
  simp only [colour,eq]
  cases s.c x y <;> decide

/-- Every old triangle pulls back to the core. -/
noncomputable def signing (s : Signing G) : Signing K := by
  classical
  refine ⟨colour f s,?_,?_⟩
  · intro x y
    have sw (x y : V) :
        (∃ u v, f u = x ∧ f v = y ∧ s.c u v = true) →
          (∃ u v, f u = y ∧ f v = x ∧ s.c u v = true) := by
      rintro ⟨u,v,l,r,p⟩
      exact ⟨v,u,r,l,(s.sym _ _).trans p⟩
    simp only [colour, show (∃ u v, f u = x ∧ f v = y ∧ s.c u v = true) ↔
      (∃ u v, f u = y ∧ f v = x ∧ s.c u v = true) from ⟨sw x y,sw y x⟩]
  · intro x y z xy yz zx
    have m : Marked K (inl x) (inl y) := ⟨xy,_,zx,K.symm yz⟩
    have n : Marked K (inl z) (inl x) := ⟨zx,_,yz,K.symm xy⟩
    obtain ⟨u,rfl⟩ := e.only _ _ m
    obtain ⟨v,rfl⟩ := e.only _ _ m.symm
    obtain ⟨w,rfl⟩ := e.only _ _ n
    rw [e.read, e.read, e.read]
    exact s.good u v w ((e.old _ _).mp xy) ((e.old _ _).mp yz) ((e.old _ _).mp zx)

theorem signing_eq (s : Signing G) (x y : U) :
    (e.signing s).c (f x) (f y) = s.c x y :=
  e.read s x y

/-- Every nonimage point is isolated, even if it has edges in the target. -/
private def imageGraph (f : U → V) (inj : Function.Injective f) (J : Graph U) : Graph V where
  adj := liftedLink f J.adj
  symm := by
    rintro _ _ ⟨u,v,l,r,p⟩
    exact ⟨v,u,r,l,J.symm p⟩
  loop := by
    rintro _ ⟨u,v,l,r,p⟩
    exact J.loop v (inj (l.trans r.symm) ▸ p)

private def senders {x y : U} (s : Senders G.oldPart x y h) :
    Senders K.oldPart (f x) (f y) h where
  a := f s.a
  b := f s.b
  same := s.same
  edge := (e.old _ _).mpr s.edge
  copy i := imageGraph f e.inj (s.copy i)
  sub := by
    rintro i _ _ ⟨u,v,rfl,rfl,p⟩
    exact (e.old _ _).mpr (s.sub i p)
  first i := ⟨x,y,rfl,rfl,s.first i⟩
  second i := ⟨s.a,s.b,rfl,rfl,s.second i⟩
  separation := by
    have sep (i : Fin h) (u v : U) (hu : u = x ∨ u = y) (hv : v = s.a ∨ v = s.b) :
        f u ≠ f v ∧ ¬ (imageGraph f e.inj (s.copy i)).adj (f u) (f v) := by
      obtain ⟨ne,none⟩ := s.separation i _ _ hu hv
      refine ⟨fun q => ne (e.inj q),?_⟩
      rintro ⟨t,w,l,r,p⟩
      exact none (by rwa [← e.inj l,← e.inj r])
    rintro i u v (rfl|rfl) (rfl|rfl) <;> apply sep <;> simp
  apart := by
    rintro i j ne _ _ _ ⟨u,v,rfl,rfl,p⟩ ⟨t,w,eq,rfl,q⟩
    have r := s.apart i j ne u v w p (e.inj eq ▸ q)
    exact r.imp (congrArg f) fun b =>
      b.imp (congrArg f) fun a => a.imp (congrArg f) (congrArg f)
  forces i c sym good :=
    s.forces i (fun u v => c (f u) (f v)) (fun _ _ => sym _ _)
      (fun u v w uv vw wu => good _ _ _ ⟨u,v,rfl,rfl,uv⟩
        ⟨v,w,rfl,rfl,vw⟩ ⟨w,u,rfl,rfl,wu⟩)

include e in
private theorem family (d : Signals G h link) (x y : V) (p : liftedLink f link x y) :
    ∃ S : Senders K.oldPart x y h, ∀ u v (q : link u v), f u = x → f v = y →
      let T := d.copies u v q
      S.a = f T.a ∧ S.b = f T.b ∧ S.same = T.same ∧
        ∀ i, (S.copy i).adj = liftedLink f (T.copy i).adj := by
  obtain ⟨u,v,rfl,rfl,q⟩ := p
  refine ⟨e.senders (d.copies _ _ q),?_⟩
  intro t w _ l r
  obtain rfl := e.inj l
  obtain rfl := e.inj r
  exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

noncomputable def signals (d : Signals G h link) : Signals K h (liftedLink f link) where
  copies x y p := (e.family d x y p).choose
  label a i := f (d.label a i)
  inj a := e.inj.comp (d.inj a)
  exact_rim := by
    intro a x y
    rw [e.rim_iff]
    constructor
    · rintro ⟨u,v,rfl,rfl,p⟩
      obtain ⟨i,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := (d.exact_rim a _ _).mp p
      · exact ⟨i,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨i,.inr ⟨rfl,rfl⟩⟩
    · rintro ⟨i,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
      · exact ⟨_,_,rfl,rfl,(d.exact_rim _ _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨_,_,rfl,rfl,(d.exact_rim _ _ _).mpr ⟨i,.inr ⟨rfl,rfl⟩⟩⟩
  covered := by
    intro a x y p
    obtain ⟨u,v,rfl,rfl,q⟩ := (e.rim_iff a x y).mp p
    exact ⟨u,v,rfl,rfl,d.covered _ _ _ q⟩
  actual := by
    rintro _ _ ⟨u,v,rfl,rfl,p⟩
    obtain ⟨a,q⟩ := d.actual _ _ p
    exact ⟨a,(e.rim_iff _ _ _).mpr ⟨u,v,rfl,rfl,q⟩⟩
  u := f d.u
  v := f d.v
  reference := by
    intro a i p
    have q := d.covered a _ _ ((d.exact_rim a _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩)
    obtain ⟨l,r,s,_⟩ := (e.family d _ _ p).choose_spec _ _ q rfl rfl
    obtain ⟨u,v,t⟩ := d.reference a i q
    exact ⟨l.trans (congrArg f u),r.trans (congrArg f v),s.trans t⟩

/-- Retain the specified reference and polarity for either ordering of
a pair whenever that ordering belongs to the original link. -/
theorem reference_eq (d : Signals G h link) (u v : U) (q : link u v) :
    let S := (e.signals d).copies (f u) (f v) ⟨u,v,rfl,rfl,q⟩
    let T := d.copies u v q
    S.a = f T.a ∧ S.b = f T.b ∧ S.same = T.same := by
  obtain ⟨l,r,s,_⟩ := (e.family d _ _ ⟨u,v,rfl,rfl,q⟩).choose_spec u v q rfl rfl
  exact ⟨l,r,s⟩

/-- The subgraphs supplied to 58 are precisely the original copies with
isolated vertices added outside the embedded old type. -/
theorem copy_eq (d : Signals G h link) (u v : U) (q : link u v) (i : Fin h) :
    (((e.signals d).copies (f u) (f v) ⟨u,v,rfl,rfl,q⟩).copy i).adj =
      liftedLink f (((d.copies u v q).copy i).adj) :=
  ((e.family d _ _ ⟨u,v,rfl,rfl,q⟩).choose_spec u v q rfl rfl).2.2.2 i

end CoreEmbedding
end Price58.R6
