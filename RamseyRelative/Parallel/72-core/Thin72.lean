import HostPrice

/-!
Remove every bare core edge. The two signal edges in a copy survive for
different reasons. A rim has a root witness, and the other edge has a
witness obtained by reversing the roles of the two signals in 58.
-/
namespace Price58.R6.Thin72
open Finset Sum Walk
variable {U : Type} {h : ℕ} {H : Graph U} {x y : U}

private def reverse (S : Senders H x y h) (pos : 0 < h) :
    Senders H S.a S.b h where
  a := x
  b := y
  same := S.same
  edge := S.sub ⟨0,pos⟩ (S.second _)
  copy := S.copy
  sub := S.sub
  first := S.second
  second := S.first
  separation i u v a b := by
    obtain ⟨ne,f⟩ := S.separation i v u b a
    exact ⟨ne.symm,fun e => f ((S.copy i).symm e)⟩
  apart i j ne u v w a b := by
    rcases S.apart i j ne u v w a b with e|e|e|e
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))
    · exact .inl e
    · exact .inr (.inl e)
  forces i c sym good := eq_comm.trans (S.forces i c sym good)

variable {G : Graph (U ⊕ Fin 3)} {link : U → U → Prop}

theorem second_marked (S : Senders G.oldPart x y h) (s : Signing G) (pos : 0 < h) :
    Marked G (inl S.a) (inl S.b) := by
  obtain ⟨Z,sz,p⟩ := (reverse S pos).centres s.c s.sym s.good
  obtain ⟨z,hz⟩ := card_pos.mp (pos.trans_le sz)
  exact ⟨(reverse S pos).edge,inl z,G.symm (p z hz).1,G.symm (p z hz).2.1⟩

variable [Fintype U]

abbrev trim (G : Graph (U ⊕ Fin 3)) := frozen G univ

theorem adj (x y : U ⊕ Fin 3) : (trim G).adj x y ↔ Marked G x y :=
  ⟨And.left,fun m => ⟨m,mem_univ _,mem_univ _⟩⟩

theorem marked (x y : U ⊕ Fin 3) (e : (trim G).adj x y) : Marked (trim G) x y := by
  obtain ⟨xy,z,zx,zy⟩ := (adj _ _).mp e
  exact ⟨e,z,(adj _ _).mpr ⟨zx,y,G.symm zy,G.symm xy⟩,(adj _ _).mpr ⟨zy,x,G.symm zx,xy⟩⟩

theorem free (b : G.Free (roots U)) : (trim G).Free (roots U) :=
  fun _ hx _ hy e => b _ hx _ hy e.1.1

theorem four (b : FourFreeOn G univ) : FourFreeOn (trim G) univ :=
  fun x hx y hy z hz w hw a c d e f k =>
    b x hx y hy z hz w hw a.1.1 c.1.1 d.1.1 e.1.1 f.1.1 k.1.1

def signing (s : Signing G) : Signing (trim G) where
  c := s.c
  sym := s.sym
  good x y z a b c := s.good x y z a.1.1 b.1.1 c.1.1

theorem rim_iff (a : Fin 3) (x y : U) : rim (trim G) a x y ↔ rim G a x y := by
  constructor
  · exact fun ⟨l,r,e⟩ => ⟨l.1.1,r.1.1,e.1.1⟩
  · rintro ⟨l,r,e⟩
    exact ⟨(adj _ _).mpr ⟨l,_,G.symm r,G.symm e⟩,
      (adj _ _).mpr ⟨r,_,G.symm l,e⟩,(adj _ _).mpr ⟨e,_,l,r⟩⟩

private def keep (G : Graph (U ⊕ Fin 3)) (J : Graph U) : Graph U where
  adj x y := J.adj x y ∧ (trim G).oldPart.adj x y
  symm e := ⟨J.symm e.1,(trim G).oldPart.symm e.2⟩
  loop x e := J.loop x e.1

/-- Restrict to the actual retained edges. Every old triangle used by
the forcing proof is still present in this same copy. -/
def senders (S : Senders G.oldPart x y h) (s : Signing G) (pos : 0 < h)
    (m : Marked G (inl x) (inl y)) : Senders (trim G).oldPart x y h where
  a := S.a
  b := S.b
  same := S.same
  edge := (adj _ _).mpr m
  copy i := keep G (S.copy i)
  sub _ _ _ e := e.2
  first i := ⟨S.first i,(adj _ _).mpr m⟩
  second i := ⟨S.second i,(adj _ _).mpr (second_marked S s pos)⟩
  separation i u v a b :=
    ⟨(S.separation i u v a b).1,fun e => (S.separation i u v a b).2 e.1⟩
  apart i j ne u v w a b := S.apart i j ne u v w a.1 b.1
  forces i c sym good := by
    apply S.forces i c sym
    intro u v w uv vw wu
    have a := S.sub i uv
    have b := S.sub i vw
    have d := S.sub i wu
    exact good _ _ _ ⟨uv,(adj _ _).mpr ⟨a,_,d,G.symm b⟩⟩
      ⟨vw,(adj _ _).mpr ⟨b,_,a,G.symm d⟩⟩ ⟨wu,(adj _ _).mpr ⟨d,_,b,G.symm a⟩⟩

def signals (d : Signals G h link) (s : Signing G) (pos : 0 < h) :
    Signals (trim G) h link where
  copies x y p := senders (d.copies x y p) s pos (d.marked p)
  label := d.label
  inj := d.inj
  exact_rim a x y := (rim_iff _ _ _).trans (d.exact_rim a x y)
  covered a x y e := d.covered a x y ((rim_iff _ _ _).mp e)
  actual x y e := by
    obtain ⟨a,t⟩ := d.actual x y e
    exact ⟨a,(rim_iff _ _ _).mpr t⟩
  u := d.u
  v := d.v
  reference := d.reference

end Price58.R6.Thin72
