import HostPrice

/-!
Transport a signed core along an induced embedding fixing the three roots.
The hypothesis on marks ensures that no new old triangles or rim edges occur.
Each sender is transported as a subgraph, leaving the other vertices isolated.
-/

namespace Price58.R6
open Finset Sum Walk FiveIndex

variable {X U : Type} (f : X ↪ U)

/-- Direct image of a relation, with no pairs outside the image. -/
def liftLink75 (link : X → X → Prop) (u v : U) : Prop :=
  ∃ x y, link x y ∧ f x = u ∧ f y = v

private theorem onImage (link : X → X → Prop) (x y : X) :
    liftLink75 f link (f x) (f y) ↔ link x y := by
  constructor
  · rintro ⟨a,b,e,ha,hb⟩
    rwa [f.injective ha, f.injective hb] at e
  · exact fun e => ⟨x,y,e,rfl,rfl⟩

private def extendCopy (J : Graph X) : Graph U where
  adj := liftLink75 f J.adj
  symm := by
    rintro _ _ ⟨x,y,e,rfl,rfl⟩
    exact ⟨y,x,J.symm e,rfl,rfl⟩
  loop := by
    rintro _ ⟨x,y,e,rfl,h⟩
    exact J.loop x ((f.injective h) ▸ e)

variable {K : Graph (X ⊕ Fin 3)} {G : Graph (U ⊕ Fin 3)}
  (induced : ∀ x y, G.adj (Sum.map f id x) (Sum.map f id y) ↔ K.adj x y)

include induced in
private theorem old (x y : X) : G.oldPart.adj (f x) (f y) ↔ K.oldPart.adj x y :=
  induced (inl x) (inl y)

variable {h : ℕ} {link : X → X → Prop}

private def senders {x y : X} (S : Senders K.oldPart x y h) :
    Senders G.oldPart (f x) (f y) h where
  a := f S.a
  b := f S.b
  same := S.same
  edge := (old f induced x y).mpr S.edge
  copy := fun i => extendCopy f (S.copy i)
  sub := by
    rintro i _ _ ⟨u,v,e,rfl,rfl⟩
    exact (old f induced u v).mpr (S.sub i e)
  first := fun i => ⟨x,y,S.first i,rfl,rfl⟩
  second := fun i => ⟨S.a,S.b,S.second i,rfl,rfl⟩
  separation := by
    have sep (i : Fin h) (u v : X) (a : u = x ∨ u = y) (b : v = S.a ∨ v = S.b) :
        f u ≠ f v ∧ ¬ (extendCopy f (S.copy i)).adj (f u) (f v) := by
      obtain ⟨ne,no⟩ := S.separation i u v a b
      exact ⟨fun e => ne (f.injective e),fun e => no ((onImage f _ u v).mp e)⟩
    rintro i _ _ (rfl|rfl) (rfl|rfl)
    · exact sep i _ _ (.inl rfl) (.inl rfl)
    · exact sep i _ _ (.inl rfl) (.inr rfl)
    · exact sep i _ _ (.inr rfl) (.inl rfl)
    · exact sep i _ _ (.inr rfl) (.inr rfl)
  apart := by
    rintro i j ne _ _ _ ⟨u,v,e,rfl,rfl⟩ ⟨u',w,d,eq,rfl⟩
    have hu := f.injective eq
    subst u'
    rcases S.apart i j ne u v w e d with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  forces := by
    intro i c sym good
    exact S.forces i (fun u v => c (f u) (f v)) (fun _ _ => sym _ _)
      fun u v w a b d => good _ _ _ ⟨u,v,a,rfl,rfl⟩ ⟨v,w,b,rfl,rfl⟩ ⟨w,u,d,rfl,rfl⟩

include induced in
/-- Fixing roots preserves their independence. -/
theorem liftFree75 (free : K.Free (roots X)) : G.Free (roots U) := by
  rintro (x|a) hx (y|b) hy e <;> simp at hx hy
  exact free _ (right_root a) _ (right_root b) ((induced (inr a) (inr b)).mp e)

variable [Fintype X]
  (only : ∀ x y, Marked G x y → x ∈ (univ.map f).disjSum univ)

include only in
private theorem source {u v : U} (e : Marked G (inl u) (inl v)) :
    ∃ x, f x = u := by
  obtain ⟨x,_,eq⟩ := mem_map.mp (inl_mem_disjSum.mp (only _ _ e))
  exact ⟨x,eq⟩

include induced only in
/-- Rim pairs are exactly the images of the original pairs for that root. -/
theorem rim75 (a : Fin 3) (u v : U) :
    rim G a u v ↔ liftLink75 f (rim K a) u v := by
  have spoke (x : X) : G.adj (inr a) (inl (f x)) ↔ K.adj (inr a) (inl x) :=
    induced (inr a) (inl x)
  constructor
  · rintro ⟨au,av,e⟩
    have m : Marked G (inl u) (inl v) := ⟨e,inr a,au,av⟩
    obtain ⟨x,rfl⟩ := source f only m
    obtain ⟨y,rfl⟩ := source f only m.symm
    exact ⟨x,y,⟨(spoke x).mp au,(spoke y).mp av,(old f induced x y).mp e⟩,rfl,rfl⟩
  · rintro ⟨x,y,⟨ax,ay,e⟩,rfl,rfl⟩
    exact ⟨(spoke x).mpr ax,(spoke y).mpr ay,(old f induced x y).mpr e⟩

/-- Extend the old signing by false on pairs outside the embedded core. -/
noncomputable def liftStart75 (s : Signing K) : Signing G := by
  classical
  let c (u v : U) := decide (liftLink75 f (fun x y => s.c x y = true) u v)
  have cc (x y : X) : c (f x) (f y) = s.c x y := by
    simp [c,onImage]
  have sym (u v : U) : c u v = true → c v u = true := by
    simp only [c, decide_eq_true_eq]
    rintro ⟨x,y,e,rfl,rfl⟩
    exact ⟨y,x,(s.sym _ _).trans e,rfl,rfl⟩
  refine ⟨c,fun u v => Bool.eq_iff_iff.mpr ⟨sym u v,sym v u⟩,?_⟩
  intro u v w uv vw wu
  have m : Marked G (inl u) (inl v) := ⟨uv,inl w,wu,G.symm vw⟩
  have n : Marked G (inl w) (inl u) := ⟨wu,inl v,vw,G.symm uv⟩
  obtain ⟨x,rfl⟩ := source f only m
  obtain ⟨y,rfl⟩ := source f only m.symm
  obtain ⟨z,rfl⟩ := source f only n
  rw [cc, cc, cc]
  exact s.good x y z ((old f induced _ _).mp uv) ((old f induced _ _).mp vw)
    ((old f induced _ _).mp wu)

/-- The sender copies keep their common reference and prescribed phase. -/
noncomputable def liftSignals75 (s : Signals K h link) :
    Signals G h (liftLink75 f link) := by
  have ex (u v : U) (p : liftLink75 f link u v) :
      ∃ T : Senders G.oldPart u v h, ∀ x y, f x = u → f y = v → ∀ q : link x y,
        T.a = f (s.copies x y q).a ∧ T.b = f (s.copies x y q).b ∧
          T.same = (s.copies x y q).same := by
    obtain ⟨x,y,q,rfl,rfl⟩ := p
    refine ⟨senders f induced (s.copies x y q),?_⟩
    intro x' y' hx hy _
    have ex' := f.injective hx
    have ey' := f.injective hy
    subst x' y'
    exact ⟨rfl,rfl,rfl⟩
  refine {
    copies := fun u v p => Classical.choose (ex u v p)
    label := fun a i => f (s.label a i)
    inj := fun a => f.injective.comp (s.inj a)
    exact_rim := ?_
    covered := ?_
    actual := ?_
    u := f s.u
    v := f s.v
    reference := ?_
  }
  · intro a u v
    rw [rim75 f induced only]
    constructor
    · rintro ⟨x,y,r,rfl,rfl⟩
      obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (s.exact_rim a x y).mp r
      · exact ⟨i,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨i,.inr ⟨rfl,rfl⟩⟩
    · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ⟨_,_,(s.exact_rim a _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩,rfl,rfl⟩
      · exact ⟨_,_,(s.exact_rim a _ _).mpr ⟨i,.inr ⟨rfl,rfl⟩⟩,rfl,rfl⟩
  · intro a u v e
    obtain ⟨x,y,r,rfl,rfl⟩ := (rim75 f induced only a u v).mp e
    exact ⟨x,y,s.covered a x y r,rfl,rfl⟩
  · rintro _ _ ⟨x,y,p,rfl,rfl⟩
    obtain ⟨a,r⟩ := s.actual x y p
    exact ⟨a,(rim75 f induced only a _ _).mpr ⟨x,y,r,rfl,rfl⟩⟩
  · intro a i p
    have q := (onImage f link _ _).mp p
    obtain ⟨ha,hb,hc⟩ := Classical.choose_spec (ex _ _ p) _ _ rfl rfl q
    obtain ⟨hu,hv,hs⟩ := s.reference a i q
    exact ⟨ha.trans (congrArg f hu),hb.trans (congrArg f hv),hc.trans hs⟩

include induced in
/-- Four-freeness on the whole core gives four-freeness on its image. -/
theorem liftFour75 (four : FourFreeOn K univ) :
    FourFreeOn G ((univ.map f).disjSum univ) := by
  have back (v : U ⊕ Fin 3) (hv : v ∈ (univ.map f).disjSum univ) :
      ∃ t, Sum.map f id t = v := by
    cases v with
    | inl u =>
      obtain ⟨x,_,rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hv)
      exact ⟨inl x,rfl⟩
    | inr a => exact ⟨inr a,rfl⟩
  intro x hx y hy z hz w hw
  obtain ⟨a,rfl⟩ := back x hx
  obtain ⟨b,rfl⟩ := back y hy
  obtain ⟨c,rfl⟩ := back z hz
  obtain ⟨d,rfl⟩ := back w hw
  simp only [induced]
  exact four a (mem_univ _) b (mem_univ _) c (mem_univ _) d (mem_univ _)

end Price58.R6
