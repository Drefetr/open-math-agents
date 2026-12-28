import Std

/-!
A degree-two fold in coordinates. The exterior type V is the old graph
after removing v and its two neighbours x,y. The old vertex type has
three extra points, the folded one has a single extra point (none).
No result in this file is imported by a numerical endpoint.
-/

namespace Erdos151.RamseyRelative.Fold

structure Data (V : Type) where
  edge : V → V → Prop
  symm : ∀ a b, edge a b → edge b a
  irr : ∀ a, ¬ edge a a
  left : V → Prop
  right : V → Prop

inductive Old (V : Type) where
  | v
  | x
  | y
  | ext (a : V)

variable {V : Type}

def before (G : Data V) : Old V → Old V → Prop
  | .v, .x => True
  | .v, .y => True
  | .x, .v => True
  | .y, .v => True
  | .x, .ext a => G.left a
  | .ext a, .x => G.left a
  | .y, .ext a => G.right a
  | .ext a, .y => G.right a
  | .ext a, .ext b => G.edge a b
  | _, _ => False

def folded (G : Data V) : Option V → Option V → Prop
  | none, none => False
  | none, some a => G.left a ∨ G.right a
  | some a, none => G.left a ∨ G.right a
  | some a, some b => G.edge a b

theorem before_symm (G : Data V) (a b : Old V) : before G a b → before G b a := by
  cases a <;> cases b <;> first | exact (fun h => h) | exact G.symm _ _

theorem before_irr (G : Data V) (a : Old V) : ¬ before G a a := by
  cases a <;> first | exact (fun h => h) | exact G.irr _

theorem folded_symm (G : Data V) (a b : Option V) : folded G a b → folded G b a := by
  cases a <;> cases b <;> first | exact (fun h => h) | exact G.symm _ _

theorem folded_irr (G : Data V) (a : Option V) : ¬ folded G a a := by
  cases a <;> first | exact (fun h => h) | exact G.irr _

def TriangleFree {W : Type} (R : W → W → Prop) : Prop :=
  ∀ a b c, R a b → R b c → R c a → False

/-- The cycle in order is v, x, ext a, ext b, y. -/
def Five (G : Data V) : Prop :=
  ∃ a b, a ≠ b ∧ G.left a ∧ G.edge a b ∧ G.right b

theorem triangle_iff (G : Data V) (h : TriangleFree (before G)) :
    TriangleFree (folded G) ↔ ¬ Five G := by
  constructor
  · intro tf five
    obtain ⟨a, b, _, ha, e, hb⟩ := five
    exact tf none (some a) (some b) (Or.inl ha) e (Or.inr hb)
  · intro noFive
    have cross (a b : V) (l : G.left a ∨ G.right a)
        (e : G.edge a b) (r : G.left b ∨ G.right b) : False := by
      have ne : a ≠ b := by
        intro eq
        subst b
        exact G.irr a e
      cases l with
      | inl la =>
        cases r with
        | inl lb => exact h .x (.ext a) (.ext b) la e lb
        | inr rb => exact noFive ⟨a, b, ne, la, e, rb⟩
      | inr ra =>
        cases r with
        | inl lb => exact noFive ⟨b, a, Ne.symm ne, lb, G.symm a b e, ra⟩
        | inr rb => exact h .y (.ext a) (.ext b) ra e rb
    intro a b c ab bc ca
    cases a with
    | none =>
      cases b with
      | none => exact ab
      | some j =>
        cases c with
        | none => exact ca
        | some k => exact cross j k ab bc ca
    | some i =>
      cases b with
      | none =>
        cases c with
        | none => exact bc
        | some k => exact cross k i bc ca ab
      | some j =>
        cases c with
        | none => exact cross i j ca ab bc
        | some k => exact h (.ext i) (.ext j) (.ext k) ab bc ca

def Independent {W : Type} (R : W → W → Prop) (S : W → Prop) : Prop :=
  ∀ a b, S a → S b → ¬ R a b

def project (S : Old V → Prop) : Option V → Prop
  | none => S .x ∧ S .y
  | some a => S (.ext a)

def expand (T : Option V → Prop) : Old V → Prop
  | .v => ¬ T none
  | .x => T none
  | .y => T none
  | .ext a => T (some a)

def collapse : Old V → Option V
  | .ext a => some a
  | _ => none

/-- Every edge inside a projected set lifts to an edge of the old set. -/
theorem lift_conflict (G : Data V) (S : Old V → Prop)
    (a b : Option V) (ha : project S a) (hb : project S b) (e : folded G a b) :
    ∃ i j, collapse i = a ∧ collapse j = b ∧ S i ∧ S j ∧ before G i j := by
  cases a with
  | none =>
    change S .x ∧ S .y at ha
    cases b with
    | none => exact False.elim e
    | some j =>
      change G.left j ∨ G.right j at e
      cases e with
      | inl l => exact ⟨.x, .ext j, rfl, rfl, ha.1, hb, l⟩
      | inr r => exact ⟨.y, .ext j, rfl, rfl, ha.2, hb, r⟩
  | some i =>
    cases b with
    | none =>
      change S .x ∧ S .y at hb
      change G.left i ∨ G.right i at e
      cases e with
      | inl l => exact ⟨.ext i, .x, rfl, rfl, ha, hb.1, l⟩
      | inr r => exact ⟨.ext i, .y, rfl, rfl, ha, hb.2, r⟩
    | some j => exact ⟨.ext i, .ext j, rfl, rfl, ha, hb, e⟩

theorem project_independent (G : Data V) (S : Old V → Prop)
    (h : Independent (before G) S) : Independent (folded G) (project S) := by
  intro a b ha hb e
  obtain ⟨i, j, _, _, hi, hj, old⟩ := lift_conflict G S a b ha hb e
  exact h i j hi hj old

theorem expand_independent (G : Data V) (T : Option V → Prop)
    (h : Independent (folded G) T) : Independent (before G) (expand T) := by
  intro i j hi hj e
  cases i with
  | v =>
    change ¬ T none at hi
    cases j with
    | x => exact hi hj
    | y => exact hi hj
    | v => exact e
    | ext _ => exact e
  | x =>
    cases j with
    | v => exact (show ¬ T none from hj) hi
    | x => exact e
    | y => exact e
    | ext a => exact h none (some a) hi hj (Or.inl e)
  | y =>
    cases j with
    | v => exact (show ¬ T none from hj) hi
    | x => exact e
    | y => exact e
    | ext a => exact h none (some a) hi hj (Or.inr e)
  | ext a =>
    cases j with
    | v => exact e
    | x => exact h (some a) none hi hj (Or.inl e)
    | y => exact h (some a) none hi hj (Or.inr e)
    | ext b => exact h (some a) (some b) hi hj e

/- Count only the exterior via a parameter. With that parameter equal to
   finite cardinality these become ordinary sizes of vertex subsets. -/

noncomputable def bit (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

noncomputable def oldSize (m : (V → Prop) → Nat) (S : Old V → Prop) : Nat :=
  m (fun a => S (.ext a)) + bit (S .v) + bit (S .x) + bit (S .y)

noncomputable def newSize (m : (V → Prop) → Nat) (T : Option V → Prop) : Nat :=
  m (fun a => T (some a)) + bit (T none)

def Spokes (S : Old V → Prop) : Prop :=
  S .v → ¬ S .x ∧ ¬ S .y

theorem independent_spokes (G : Data V) (S : Old V → Prop)
    (h : Independent (before G) S) : Spokes S := by
  intro v
  exact ⟨fun x => h .v .x v x trivial, fun y => h .v .y v y trivial⟩

theorem project_size (m : (V → Prop) → Nat) (S : Old V → Prop) (h : Spokes S) :
    oldSize m S ≤ newSize m (project S) + 1 := by
  classical
  by_cases hv : S .v
  · obtain ⟨hx, hy⟩ := h hv
    simp [oldSize, newSize, project, bit, hv, hx, hy] <;> omega
  · by_cases hx : S .x <;> by_cases hy : S .y <;>
      simp [oldSize, newSize, project, bit, hv, hx, hy] <;> omega

theorem expand_size (m : (V → Prop) → Nat) (T : Option V → Prop) :
    oldSize m (expand T) = newSize m T + 1 := by
  classical
  by_cases h : T none <;> simp [oldSize, newSize, expand, bit, h] <;> omega

def Cap {W : Type} (R : W → W → Prop) (size : (W → Prop) → Nat) (a : Nat) : Prop :=
  ∀ S, Independent R S → size S ≤ a

def Exact {W : Type} (R : W → W → Prop) (size : (W → Prop) → Nat) (a : Nat) : Prop :=
  Cap R size a ∧ ∃ S, Independent R S ∧ size S = a

theorem cap_iff (G : Data V) (m : (V → Prop) → Nat) (a : Nat) :
    Cap (before G) (oldSize m) (a + 1) ↔ Cap (folded G) (newSize m) a := by
  constructor
  · intro bound T hT
    have b := bound (expand T) (expand_independent G T hT)
    rw [expand_size] at b
    omega
  · intro bound S hS
    have b := bound (project S) (project_independent G S hS)
    have p := project_size m S (independent_spokes G S hS)
    omega

theorem exact_iff (G : Data V) (m : (V → Prop) → Nat) (a : Nat) :
    Exact (before G) (oldSize m) (a + 1) ↔ Exact (folded G) (newSize m) a := by
  constructor
  · intro old
    obtain ⟨cap, S, hS, eq⟩ := old
    have bound := (cap_iff G m a).mp cap
    have hT := project_independent G S hS
    refine ⟨bound, project S, hT, ?_⟩
    have hi := bound (project S) hT
    have lo := project_size m S (independent_spokes G S hS)
    omega
  · intro hnew
    obtain ⟨cap, T, hT, eq⟩ := hnew
    refine ⟨(cap_iff G m a).mpr cap, expand T, expand_independent G T hT, ?_⟩
    rw [expand_size, eq]

/-- On a triangle-free capped graph this is the obstruction to adjoining
    a vertex with arbitrary neighbourhood while keeping all old edges. -/
def Blocked {W : Type} (R : W → W → Prop) (size : (W → Prop) → Nat)
    (a : Nat) : Prop :=
  Cap R size a ∧ ∀ A, Independent R A →
    ∃ S, Independent R S ∧ size S = a ∧ ∀ u, A u → ¬ S u

theorem blocked_fold (G : Data V) (m : (V → Prop) → Nat) (a : Nat)
    (h : Blocked (before G) (oldSize m) (a + 1)) :
    Blocked (folded G) (newSize m) a := by
  have cap := (cap_iff G m a).mp h.1
  refine ⟨cap, ?_⟩
  intro A hA
  obtain ⟨S, hS, eq, miss⟩ := h.2 (expand A) (expand_independent G A hA)
  have hT := project_independent G S hS
  refine ⟨project S, hT, ?_, ?_⟩
  · have hi := cap (project S) hT
    have lo := project_size m S (independent_spokes G S hS)
    omega
  · intro u hu ht
    cases u with
    | none =>
      change S .x ∧ S .y at ht
      exact miss .x hu ht.1
    | some i => exact miss (.ext i) hu ht

/-- An oversized set whose only possible internal edge is the specified
    unordered pair. Together with the cap this witnesses criticality. -/
def Witness {W : Type} (R : W → W → Prop) (size : (W → Prop) → Nat)
    (a : Nat) (p q : W) (S : W → Prop) : Prop :=
  a < size S ∧ ∀ i j, S i → S j → R i j →
    (i = p ∧ j = q) ∨ (i = q ∧ j = p)

def Critical {W : Type} (R : W → W → Prop) (size : (W → Prop) → Nat)
    (a : Nat) : Prop :=
  Cap R size a ∧ ∀ p q, R p q → ∃ S, Witness R size a p q S

theorem project_witness (G : Data V) (m : (V → Prop) → Nat) (a : Nat)
    (p q : Old V) (S : Old V → Prop) (ne : collapse p ≠ collapse q)
    (w : Witness (before G) (oldSize m) (a + 1) p q S) :
    Witness (folded G) (newSize m) a (collapse p) (collapse q) (project S) := by
  have sep (i j : Old V) (hi : S i) (hj : S j) (e : before G i j) :
      collapse i ≠ collapse j := by
    cases w.2 i j hi hj e with
    | inl f => rw [f.1, f.2]; exact ne
    | inr f => rw [f.1, f.2]; exact Ne.symm ne
  have spokes : Spokes S := by
    intro hv
    exact ⟨fun hx => sep .v .x hv hx trivial rfl, fun hy => sep .v .y hv hy trivial rfl⟩
  constructor
  · have big := w.1
    have lo := project_size m S spokes
    omega
  · intro u v hu hv e
    obtain ⟨i, j, eqi, eqj, hi, hj, f⟩ := lift_conflict G S u v hu hv e
    cases w.2 i j hi hj f with
    | inl eq =>
      exact Or.inl ⟨eqi.symm.trans (congrArg collapse eq.1),
                    eqj.symm.trans (congrArg collapse eq.2)⟩
    | inr eq =>
      exact Or.inr ⟨eqi.symm.trans (congrArg collapse eq.1),
                    eqj.symm.trans (congrArg collapse eq.2)⟩

theorem critical_fold (G : Data V) (m : (V → Prop) → Nat) (a : Nat)
    (h : Critical (before G) (oldSize m) (a + 1)) :
    Critical (folded G) (newSize m) a := by
  refine ⟨(cap_iff G m a).mp h.1, ?_⟩
  intro u v e
  have all (t : Option V) : project (fun _ : Old V => True) t := by
    cases t with
    | none => exact ⟨trivial, trivial⟩
    | some _ => exact trivial
  obtain ⟨p, q, ep, eq, _, _, old⟩ :=
    lift_conflict G (fun _ => True) u v (all u) (all v) e
  have ne : collapse p ≠ collapse q := by
    rw [ep, eq]
    intro same
    rw [same] at e
    exact folded_irr G v e
  obtain ⟨S, w⟩ := h.2 p q old
  have w' := project_witness G m a p q S ne w
  rw [ep, eq] at w'
  exact ⟨project S, w'⟩

/-- A critical degree-two vertex cannot lie on a four-cycle. -/
theorem no_square (G : Data V) (m : (V → Prop) → Nat) (a : Nat)
    (h : Critical (before G) (oldSize m) (a + 1)) (b : V)
    (l : G.left b) (r : G.right b) : False := by
  obtain ⟨S, w⟩ := h.2 .x (.ext b) l
  have ne : collapse (Old.x : Old V) ≠ collapse (.ext b) := by
    change (none : Option V) ≠ some b
    intro eq
    cases eq
  have w' := project_witness G m a .x (.ext b) S ne w
  have blocked (hx : project S none) (hb : project S (some b)) : False := by
    change S .x ∧ S .y at hx
    cases w.2 .y (.ext b) hx.2 hb r with
    | inl eq => cases eq.1
    | inr eq => cases eq.1
  have ind : Independent (folded G) (project S) := by
    intro i j hi hj e
    cases w'.2 i j hi hj e with
    | inl eq =>
      rw [eq.1] at hi
      rw [eq.2] at hj
      exact blocked hi hj
    | inr eq =>
      rw [eq.1] at hi
      rw [eq.2] at hj
      exact blocked hj hi
  exact (Nat.not_lt_of_ge ((cap_iff G m a).mp h.1 (project S) ind)) w'.1

#print axioms triangle_iff
#print axioms cap_iff
#print axioms exact_iff
#print axioms blocked_fold
#print axioms critical_fold
#print axioms no_square

end Erdos151.RamseyRelative.Fold
