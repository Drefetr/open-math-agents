import Init

/-!
Signed exchange on a retained vertex domain. E indexes the original edges,
tri is triangle incidence, live restricts to the domain, and sel marks pairs
whose two endpoints were selected. No graph library is needed.
-/

namespace Erdos151.RamseyRelative.Exchange95

structure Instance (E : Type) where
  tri : E → E → E → Prop
  rot : ∀ {e f g}, tri e f g → tri f g e
  live : E → Prop
  link : E → Prop
  sparse : ∀ {e f g}, tri e f g → link e → ¬link f
  pos : E → Prop
  neg : E → Prop
  supported : ∀ {e}, pos e → ∃ f g, tri e f g
  signs : ∀ {e}, pos e → ¬neg e
  split : ∀ {e f g}, tri e f g →
    (pos e ∨ neg e ∨ pos f ∨ neg f ∨ pos g ∨ neg g) →
    (pos e ∨ pos f ∨ pos g) ∧ (neg e ∨ neg f ∨ neg g)

namespace Instance

variable {E : Type} (I : Instance E)

def kept (e : E) : Prop := I.live e ∧ ¬I.pos e

def pair (e : E) : Prop :=
  ∃ f g, I.tri e f g ∧ I.kept f ∧ I.kept g

def finalEdge (e : E) : Prop :=
  I.kept e ∨ (I.live e ∧ I.link e ∧ I.pos e ∧ ¬I.pair e)

def Safe (edges sel : E → Prop) : Prop :=
  (∀ e, sel e → edges e → ∃ f g, I.tri e f g ∧ edges f ∧ edges g) ∧
  (∀ e f g, I.tri e f g → sel e → sel f → sel g → edges e → edges f → edges g → False)

theorem unchanged {e : E} (h : I.finalEdge e) (n : ¬I.link e) : I.kept e := by
  rcases h with a | a
  · exact a
  · exact (n a.2.1).elim

theorem triangle_kept {e f g : E} (t : I.tri e f g) (a : I.finalEdge e)
    (b : I.finalEdge f) (c : I.finalEdge g) : I.kept e := by
  rcases a with a | ⟨_, l, _, h⟩
  · exact a
  · have ng : ¬I.link g := fun k => I.sparse (I.rot (I.rot t)) k l
    exact (h ⟨f, g, t, I.unchanged b (I.sparse t l), I.unchanged c ng⟩).elim

theorem negative_forbidden {sel : E → Prop} (hs : I.Safe I.finalEdge sel)
    {e : E} (a : sel e) (b : I.live e) (c : I.neg e) : False := by
  have h : I.finalEdge e := .inl ⟨b, fun p => I.signs p c⟩
  obtain ⟨f,g,t,bf,bg⟩ := hs.1 e a h
  have kf := I.triangle_kept (I.rot t) bf bg h
  have kg := I.triangle_kept (I.rot (I.rot t)) bg h bf
  rcases (I.split t (.inr (.inl c))).1 with p | p | p
  · exact I.signs p c
  · exact kf.2 p
  · exact kg.2 p

theorem lift {sel : E → Prop} (hs : I.Safe I.finalEdge sel)
    (domain : ∀ e, sel e → I.live e) : I.Safe (fun _ => True) sel := by
  constructor
  · intro e a _
    by_cases p : I.pos e
    · obtain ⟨f,g,t⟩ := I.supported p
      exact ⟨f,g,t,trivial,trivial⟩
    · obtain ⟨f,g,t,_,_⟩ := hs.1 e a (.inl ⟨domain e a,p⟩)
      exact ⟨f,g,t,trivial,trivial⟩
  · intro e f g t a b c _ _ _
    have neither : ¬(I.pos e ∨ I.pos f ∨ I.pos g) := by
      intro pos
      have touched : I.pos e ∨ I.neg e ∨ I.pos f ∨ I.neg f ∨ I.pos g ∨ I.neg g := by
        grind
      rcases (I.split t touched).2 with n | n | n
      · exact I.negative_forbidden hs a (domain e a) n
      · exact I.negative_forbidden hs b (domain f b) n
      · exact I.negative_forbidden hs c (domain g c) n
    exact hs.2 e f g t a b c
      (.inl ⟨domain e a, fun p => neither (.inl p)⟩)
      (.inl ⟨domain f b, fun p => neither (.inr (.inl p))⟩)
      (.inl ⟨domain g c, fun p => neither (.inr (.inr p))⟩)

theorem private_pair {sel : E → Prop} (hs : I.Safe I.finalEdge sel)
    {e : E} (a : sel e) (b : I.live e) (l : I.link e) : I.pair e := by
  apply Classical.byContradiction
  intro none
  have h : I.finalEdge e := by
    by_cases p : I.pos e
    · exact .inr ⟨b,l,p,none⟩
    · exact .inl ⟨b,p⟩
  obtain ⟨f,g,t,bf,bg⟩ := hs.1 e a h
  exact none ⟨f,g,t,I.triangle_kept (I.rot t) bf bg h,
    I.triangle_kept (I.rot (I.rot t)) bg h bf⟩

theorem minority {sel : E → Prop} (hs : I.Safe I.finalEdge sel)
    (full : ∀ {e f g}, I.tri e f g → I.pos e ∨ I.neg e)
    {e : E} (a : sel e) (b : I.live e) (l : I.link e) :
    ∃ f g, I.tri e f g ∧ I.live f ∧ I.live g ∧ I.pos e ∧ I.neg f ∧ I.neg g := by
  obtain ⟨f,g,t,kf,kg⟩ := I.private_pair hs a b l
  exact ⟨f,g,t,kf.1,kg.1,(full t).resolve_right (I.negative_forbidden hs a b),
    (full (I.rot t)).resolve_left kf.2, (full (I.rot (I.rot t))).resolve_left kg.2⟩

end Instance

/-- Charge after restoring a labels, paying for y extra deletions and
losing at most h per removed root from the site gain. -/
theorem charge (L x g base a y g' h k : Nat)
    (original : base + g ≤ L + x)
    (test : base + g' + a ≤ L + x + y)
    (loss : g ≤ g' + h*k) :
    a ≤ (L + x - (base + g)) + y + h*k := by
  omega

end Erdos151.RamseyRelative.Exchange95

open Erdos151.RamseyRelative.Exchange95
#print axioms Instance.lift
#print axioms Instance.private_pair
#print axioms Instance.minority
#print axioms charge
