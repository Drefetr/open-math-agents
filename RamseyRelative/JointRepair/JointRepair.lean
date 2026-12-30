import Return

/-!
A site is a new vertex, with a row of contacts in the actual remainder.
Only independent rows and triangle-free site graphs are used here.
Import the graph and intrinsic marking definitions of 78.
-/
namespace Erdos151.JointRepair
open Erdos151.Return78

variable {V S : Type} (G : Graph V) (R : V → Prop) (F : Graph S)
    (U : S → V → Prop)

def link : Sum V S → Sum V S → Prop
  | .inl x, .inl y => G.adj x y
  | .inl x, .inr s => U s x
  | .inr s, .inl x => U s x
  | .inr s, .inr t => F.adj s t

def output : Graph (Sum V S) where
  adj := link G F U
  symm := by
    rintro (x|s) (y|t) h
    · exact G.symm h
    · exact h
    · exact h
    · exact F.symm h
  loopless := by
    rintro (x|s)
    · exact G.loopless x
    · exact F.loopless s

def domain : Sum V S → Prop
  | .inl x => R x
  | .inr _ => True

def parts (A : V → Prop) (B : S → Prop) : Sum V S → Prop
  | .inl x => A x
  | .inr s => B s

structure Legal : Prop where
  tri : ∀ a b c, ¬ Triangle F a b c
  row : ∀ s x y, R x → R y → U s x → U s y → ¬ G.adj x y
  sep : ∀ s t x, F.adj s t → R x → U s x → U t x → False

theorem no_site_triangle (h : Legal G R F U) (s : S) (a b : Sum V S)
    (ha : domain R a) (hb : domain R b) :
    ¬ Triangle (output G F U) (.inr s) a b := by
  rcases a with x|t <;> rcases b with y|u <;> rintro ⟨p,q,r⟩
  · exact h.row s x y ha hb p q r
  · exact h.sep s u x q ha p r
  · exact h.sep s t y p hb q r
  · exact h.tri s t u ⟨p,q,r⟩

def NoFour {T : Type} (H : Graph T) (D : T → Prop) : Prop :=
  ∀ a b c d, D a → D b → D c → D d →
    H.adj a b → H.adj a c → H.adj a d → H.adj b c → H.adj b d → H.adj c d → False

theorem no_four (h : Legal G R F U) (free : NoFour G R) :
    NoFour (output G F U) (domain R) := by
  intro a b c d ha hb hc hd ab ac ad bc bd cd
  cases a with
  | inr s => exact no_site_triangle G R F U h s b c hb hc ⟨ab,ac,bc⟩
  | inl x =>
    cases b with
    | inr s => exact no_site_triangle G R F U h s c d hc hd ⟨bc,bd,cd⟩
    | inl y =>
      cases c with
      | inr s => exact no_site_triangle G R F U h s (.inl x) (.inl y) ha hb ⟨ac,bc,ab⟩
      | inl z =>
        cases d with
        | inr s => exact no_site_triangle G R F U h s (.inl x) (.inl y) ha hb ⟨ad,bd,ab⟩
        | inl w => exact free x y z w ha hb hc hd ab ac ad bc bd cd

theorem project (h : Legal G R F U) {A : V → Prop} {B : S → Prop}
    (ok : SafeIn (output G F U) (domain R) (parts A B)) :
    SafeIn G R A ∧ (∀ s t, B s → B t → ¬ F.adj s t) ∧
      (∀ s x, B s → A x → ¬ U s x) := by
  have old : ∀ x, A x → R x := fun x hx => ok.1 (.inl x) hx
  have bare : ∀ s w, B s → parts A B w → ¬ (output G F U).adj (.inr s) w := by
    intro s w hs hw e
    obtain ⟨_, z, hz, sz, wz⟩ := ok.2.1 (.inr s) w hs hw e
    exact no_site_triangle G R F U h s w z (ok.1 w hw) hz ⟨e, sz, wz⟩
  refine ⟨⟨old, ?_, ?_⟩, fun s t hs ht => bare s (.inr t) hs ht,
    fun s x hs hx => bare s (.inl x) hs hx⟩
  · intro x y hx hy xy
    obtain ⟨_, z, hz, xz, yz⟩ := ok.2.1 (.inl x) (.inl y) hx hy xy
    cases z with
    | inl z => exact ⟨xy,z,hz,xz,yz⟩
    | inr s => exact False.elim (h.row s x y (old x hx) (old y hy) xz yz xy)
  · intro x y z hx hy hz ht
    exact ok.2.2 (.inl x) (.inl y) (.inl z) hx hy hz ⟨ht.1,ht.2.1,ht.2.2⟩

/-- All conflicts involving roots must either be impossible or meet a
    forbidden row of a restored root. The link test uses intrinsic witnesses. -/
structure Covers (P : V → Prop) (W : V → V → Prop) : Prop where
  safe : Safe G P
  spoke : ∀ u x, P u → R x → G.adj u x → ¬ W u x →
    MarkedIn G (fun _ => True) u x
  single : ∀ u x y, P u → R x → R y → Triangle G u x y →
    MarkedIn G R x y → W u x ∨ W u y
  double : ∀ u v x, P u → P v → R x → Triangle G u v x → W u x ∨ W v x

theorem restore {P W} (h : Covers G R P W) {A D : V → Prop}
    (ok : SafeIn G R A) (sub : ∀ u, D u → P u)
    (avoid : ∀ u x, D u → A x → ¬ W u x) :
    Safe G (fun x => A x ∨ D x) := by
  have one : ∀ u x y, D u → A x → A y → ¬ Triangle G u x y := by
    intro u x y hu hx hy ht
    exact (h.single u x y (sub _ hu) (ok.1 _ hx) (ok.1 _ hy) ht
      (ok.2.1 _ _ hx hy ht.2.2)).elim (avoid _ _ hu hx) (avoid _ _ hu hy)
  have two : ∀ u v x, D u → D v → A x → ¬ Triangle G u v x := by
    intro u v x hu hv hx ht
    exact (h.double u v x (sub _ hu) (sub _ hv) (ok.1 _ hx) ht).elim
      (avoid _ _ hu hx) (avoid _ _ hv hx)
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · rintro x y (hx|hx) (hy|hy) e
    · exact ok.ambient.2.1 _ _ hx hy e
    · obtain ⟨_,z,hz,yz,xz⟩ :=
        h.spoke y x (sub _ hy) (ok.1 _ hx) (G.symm e) (avoid _ _ hy hx)
      exact ⟨e,z,hz,xz,yz⟩
    · exact h.spoke x y (sub _ hx) (ok.1 _ hy) e (avoid _ _ hx hy)
    · exact h.safe.2.1 _ _ (sub _ hx) (sub _ hy) e
  · rintro x y z (hx|hx) (hy|hy) (hz|hz) ⟨p,q,r⟩
    · exact ok.2.2 _ _ _ hx hy hz ⟨p,q,r⟩
    · exact one _ _ _ hz hx hy ⟨G.symm q,G.symm r,p⟩
    · exact one _ _ _ hy hx hz ⟨G.symm p,r,q⟩
    · exact two _ _ _ hy hz hx ⟨r,G.symm p,G.symm q⟩
    · exact one _ _ _ hx hy hz ⟨p,q,r⟩
    · exact two _ _ _ hx hz hy ⟨q,p,G.symm r⟩
    · exact two _ _ _ hx hy hz ⟨p,q,r⟩
    · exact h.safe.2.2 _ _ _ (sub _ hx) (sub _ hy) (sub _ hz) ⟨p,q,r⟩

/-- Count a selection by its two lists of distinct old and new vertices.
For every independent site list, the profile supplies enough distinct roots
whose forbidden contacts are excluded by these sites. Take h = 0 for
a direct reduction, or allow h units of additional cap in a chain. -/
theorem cap {P W} (laws : Legal G R F U) (pay : Covers G R P W)
    (disj : ∀ x, P x → ¬ R x) {C d h : Nat}
    (bound : ∀ l : List V, l.Nodup → Safe G (fun x => x ∈ l) → l.length ≤ C)
    (profile : ∀ b : List S, b.Nodup → (∀ s t, s ∈ b → t ∈ b → ¬ F.adj s t) →
      ∃ l : List V, l.Nodup ∧ (∀ u ∈ l, P u) ∧ b.length + d ≤ l.length + h ∧
        ∀ u ∈ l, ∀ x, R x → W u x → ∃ s ∈ b, U s x)
    (a : List V) (b : List S) (ha : a.Nodup) (hb : b.Nodup)
    (ok : SafeIn (output G F U) (domain R)
      (parts (fun x => x ∈ a) (fun s => s ∈ b))) :
    a.length + b.length + d ≤ C + h := by
  obtain ⟨old, ind, miss⟩ := project G R F U laws ok
  obtain ⟨l, hl, sub, len, rows⟩ := profile b hb ind
  have back := restore G R pay (D := fun x => x ∈ l) old sub (by
    intro u x hu hx hw
    obtain ⟨s,hs,h⟩ := rows u hu x (old.1 x hx) hw
    exact miss _ _ hs hx h)
  have nd : (a ++ l).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨ha,hl,fun x hx y hy e => disj y (sub y hy) (e ▸ old.1 x hx)⟩
  have hs : Safe G (fun x => x ∈ a ++ l) := by
    simp only [List.mem_append]
    exact back
  have h := bound _ nd hs
  rw [List.length_append] at h
  omega

#print axioms no_site_triangle
#print axioms no_four
#print axioms project
#print axioms restore
#print axioms cap
end Erdos151.JointRepair
