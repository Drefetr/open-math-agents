/-!
# Returning a safe set after vertex deletion

Standalone Lean 4, using only the prelude imported by default.  All sets are
predicates on the original vertex type.  In particular a witness to marking
in a restriction must belong to that restriction, though it need not belong
to the tested safe set.  No finiteness or clique bound is needed here.

For safe D, `returns_iff_hits` identifies the feasible erasures X in the
definition of Γ(D).  To minimise on a finite graph, range X over subsets
of the complement of D.  The obligations are one-point sets and three-point
sets.  A single chosen vertex meets every obligation containing it.
-/

namespace Erdos151.Return78

universe u
variable {V : Type u}

structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  loopless : ∀ a, ¬ adj a a

variable (G : Graph V)

def Triangle (x y z : V) : Prop :=
  G.adj x y ∧ G.adj x z ∧ G.adj y z

def MarkedIn (U : V → Prop) (x y : V) : Prop :=
  G.adj x y ∧ ∃ z, U z ∧ G.adj x z ∧ G.adj y z

/-- Safety in the induced graph on U, with markings recomputed there. -/
def SafeIn (U A : V → Prop) : Prop :=
  (∀ x, A x → U x) ∧
  (∀ x y, A x → A y → G.adj x y → MarkedIn G U x y) ∧
  (∀ x y z, A x → A y → A z → ¬ Triangle G x y z)

def Safe (A : V → Prop) : Prop := SafeIn G (fun _ => True) A

def remainder (D X : V → Prop) (x : V) : Prop := ¬ D x ∧ ¬ X x

def Returns (D R : V → Prop) : Prop :=
  ∀ A, SafeIn G R A → Safe G (fun x => D x ∨ A x)

def pair (x y z : V) : Prop := z = x ∨ z = y

/-- Repetition x = y tests the singleton. -/
def PairTests (D R : V → Prop) : Prop :=
  ∀ x y, SafeIn G R (pair x y) → Safe G (fun z => D z ∨ pair x y z)

/-- Exterior bare contacts and exterior tips over edges within D. -/
def Forced (D : V → Prop) (x : V) : Prop :=
  ¬ D x ∧
    ((∃ d, D d ∧ G.adj d x ∧ ¬ MarkedIn G (fun _ => True) d x) ∨
     (∃ d e, D d ∧ D e ∧ Triangle G d e x))

/-- The pair x,y would conflict with a point of D if it retained z as a tip.
All three vertices are exterior.  The role of z may vary across triples. -/
def Triple (D : V → Prop) (x y z : V) : Prop :=
  ¬ D x ∧ ¬ D y ∧ ¬ D z ∧ Triangle G x y z ∧
  ∃ d, D d ∧ Triangle G d x y

def Hits (D X : V → Prop) : Prop :=
  (∀ x, Forced G D x → X x) ∧
  (∀ x y z, Triple G D x y z → X x ∨ X y ∨ X z)

variable {G} {D R X A U : V → Prop} {x y z : V}

private theorem MarkedIn.swap (h : MarkedIn G U x y) : MarkedIn G U y x := by
  obtain ⟨hxy, z, hz, hxz, hyz⟩ := h
  exact ⟨G.symm hxy, z, hz, hyz, hxz⟩

theorem SafeIn.ambient (h : SafeIn G U A) : Safe G A := by
  refine ⟨fun _ _ => trivial, ?_, h.2.2⟩
  intro x y hx hy hxy
  obtain ⟨_, z, _, hxz, hyz⟩ := h.2.1 x y hx hy hxy
  exact ⟨hxy, z, trivial, hxz, hyz⟩

private theorem safe_pair (hx : R x) (hy : R y)
    (hm : G.adj x y → MarkedIn G R x y) : SafeIn G R (pair x y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · exact hx
    · exact hy
  · rintro a b (rfl | rfl) (rfl | rfl) hab
    · exact False.elim (G.loopless _ hab)
    · exact hm hab
    · exact (hm (G.symm hab)).swap
    · exact False.elim (G.loopless _ hab)
  · rintro a b c (rfl | rfl) (rfl | rfl) (rfl | rfl) ⟨hab, hac, hbc⟩
    all_goals first | exact G.loopless _ hab | exact G.loopless _ hac | exact G.loopless _ hbc

theorem pairTests_hits (h : PairTests G D (remainder D X)) : Hits G D X := by
  constructor
  · rintro x ⟨hdx, hforce⟩
    apply Classical.byContradiction
    intro hxx
    have hr : remainder D X x := ⟨hdx, hxx⟩
    have hs := h x x (safe_pair hr hr (fun e => False.elim (G.loopless _ e)))
    have hx : D x ∨ pair x x x := .inr (.inl rfl)
    rcases hforce with ⟨d, hd, e, hb⟩ | ⟨d, f, hd, hf, ht⟩
    · exact hb (hs.2.1 d x (.inl hd) hx e)
    · exact hs.2.2 d f x (.inl hd) (.inl hf) hx ht
  · rintro x y z ⟨hdx, hdy, hdz, ⟨hxy, hxz, hyz⟩, d, hd, ht⟩
    by_cases ex : X x
    · exact .inl ex
    by_cases ey : X y
    · exact .inr (.inl ey)
    refine .inr (.inr ?_)
    apply Classical.byContradiction
    intro ez
    have hs := h x y (safe_pair ⟨hdx, ex⟩ ⟨hdy, ey⟩
      (fun _ => ⟨hxy, z, ⟨hdz, ez⟩, hxz, hyz⟩))
    exact hs.2.2 d x y (.inl hd) (.inr (.inl rfl)) (.inr (.inr rfl)) ht

private theorem Triangle.rotate (h : Triangle G x y z) : Triangle G y z x :=
  ⟨h.2.2, G.symm h.1, G.symm h.2.1⟩

theorem hits_returns (hD : Safe G D) (h : Hits G D X) :
    Returns G D (remainder D X) := by
  intro A hA
  have contact : ∀ d x, D d → A x → G.adj d x → MarkedIn G (fun _ => True) d x := by
    intro d x hd hx e
    obtain ⟨hdx, ex⟩ := hA.1 x hx
    exact Classical.byContradiction fun b => ex (h.1 x ⟨hdx, .inl ⟨d, hd, e, b⟩⟩)
  have two : ∀ d f x, D d → D f → A x → ¬ Triangle G d f x := by
    intro d f x hd hf hx ht
    obtain ⟨hdx, ex⟩ := hA.1 x hx
    exact ex (h.1 x ⟨hdx, .inr ⟨d, f, hd, hf, ht⟩⟩)
  have one : ∀ d x y, D d → A x → A y → ¬ Triangle G d x y := by
    intro d x y hd hx hy ht
    obtain ⟨hdx, ex⟩ := hA.1 x hx
    obtain ⟨hdy, ey⟩ := hA.1 y hy
    obtain ⟨e, z, ⟨hdz, ez⟩, hxz, hyz⟩ := hA.2.1 x y hx hy ht.2.2
    exact (h.2 x y z ⟨hdx, hdy, hdz, ⟨e, hxz, hyz⟩, d, hd, ht⟩).elim ex
      (fun h' => h'.elim ey ez)
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · rintro x y (hx | hx) (hy | hy) e
    · exact hD.2.1 x y hx hy e
    · exact contact x y hx hy e
    · exact (contact y x hy hx (G.symm e)).swap
    · exact hA.ambient.2.1 x y hx hy e
  · rintro x y z (hx | hx) (hy | hy) (hz | hz) ht
    · exact hD.2.2 x y z hx hy hz ht
    · exact two x y z hx hy hz ht
    · exact two z x y hz hx hy ht.rotate.rotate
    · exact one x y z hx hy hz ht
    · exact two y z x hy hz hx ht.rotate
    · exact one y z x hy hz hx ht.rotate
    · exact one z x y hz hx hy ht.rotate.rotate
    · exact hA.2.2 x y z hx hy hz ht

theorem returns_iff_hits (hD : Safe G D) :
    Returns G D (remainder D X) ↔ Hits G D X :=
  ⟨fun h => pairTests_hits (fun x y => h (pair x y)), hits_returns hD⟩

theorem returns_iff_pairTests (hD : Safe G D) :
    Returns G D (remainder D X) ↔ PairTests G D (remainder D X) :=
  ⟨fun h x y => h (pair x y), fun h => hits_returns hD (pairTests_hits h)⟩

#print axioms returns_iff_hits
#print axioms returns_iff_pairTests

end Erdos151.Return78
