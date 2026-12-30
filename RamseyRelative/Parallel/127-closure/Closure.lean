import Return

namespace Erdos151.Closure127
open Erdos151.Return78

variable {V : Type} {P F T U : V → Prop} {L M : V → V → Prop}

structure Link (P F : V → Prop) (L M : V → V → Prop) : Prop where
  seed : ∀ {x}, F x → P x
  left : ∀ {x y}, L x y → P x
  flip : ∀ {x y}, L x y → L y x
  sub : ∀ {x y}, M x y → L x y
  rev : ∀ {x y}, M x y → M y x

def Independent (L : V → V → Prop) (A : V → Prop) :=
  ∀ ⦃x y⦄, A x → A y → ¬ L x y

def Iso (L : V → V → Prop) (U : V → Prop) (x : V) :=
  U x ∧ ∀ y, U y → ¬ L x y

structure Row (P F : V → Prop) (L M : V → V → Prop) (U : V → Prop) : Prop where
  inside : ∀ x, U x → P x
  forced : ∀ x, F x → Iso L U x
  pair : ∀ x y, M x y → ¬ (U x ∧ U y) → Iso L U x ∨ Iso L U y

inductive X (F : V → Prop) (L M : V → V → Prop) : V → Prop
  | start {x} : F x → X F L M x
  | step {x y z} : X F L M x → L x y → M y z → X F L M z

def canonical (P F : V → Prop) (L M : V → V → Prop) (y : V) :=
  P y ∧ ∀ x, X F L M x → ¬ L x y

theorem forcedClosure (r : Row P F L M U) {x} (h : X F L M x) : Iso L U x := by
  induction h with
  | start f => exact r.forced _ f
  | step _ l m ih =>
    have out := fun uy => ih.2 _ uy l
    exact (r.pair _ _ m (fun both => out both.1)).resolve_left (fun i => out i.1)

theorem build (g : Link P F L M) (h : Independent L (X F L M)) :
    Row P F L M (canonical P F L M) := by
  classical
  have iso : ∀ {x}, X F L M x → Iso L (canonical P F L M) x := by
    intro x hx
    have px : P x := by
      cases hx with
      | start f => exact g.seed f
      | step _ _ m => exact g.left (g.flip (g.sub m))
    exact ⟨⟨px, fun _ hy => h hy hx⟩, fun _ uy => uy.2 _ hx⟩
  have push : ∀ {x y}, M x y → ¬ canonical P F L M x → Iso L (canonical P F L M) y := by
    intro x y m out
    apply iso
    exact Classical.byContradiction fun n =>
      out ⟨g.left (g.sub m), fun _ hz l => n (.step hz l m)⟩
  refine ⟨fun _ u => u.1, fun _ f => iso (.start f), ?_⟩
  intro x y m out
  by_cases ux : canonical P F L M x
  · exact .inl (push (g.rev m) fun uy => out ⟨ux, uy⟩)
  · exact .inr (push m ux)

theorem row_iff (g : Link P F L M) :
    (∃ U, Row P F L M U) ↔ Independent L (X F L M) := by
  constructor
  · rintro ⟨_, r⟩ x y hx hy
    exact (forcedClosure r hx).2 y (forcedClosure r hy).1
  · exact fun h => ⟨_, build g h⟩

/-- The flag says which edge comes next. Only the M phase may stop.
The list includes both endpoints. -/
inductive Alt (L M : V → V → Prop) (b : V) : Bool → V → List V → Prop
  | stop : Alt L M b false b [b]
  | cons {s : Bool} {x y xs} : (if s then L else M) x y →
      Alt L M b (!s) y xs → Alt L M b s x (x :: xs)

def Block (F : V → Prop) (L M : V → V → Prop) :=
  ∃ a b xs, F a ∧ F b ∧ Alt L M b true a xs

theorem walk_iff (g : Link P F L M) :
    Independent L (X F L M) ↔ ¬ Block F L M := by
  have finish : ∀ {x}, X F L M x → ∀ {y}, L y x →
      ∃ b xs, F b ∧ Alt L M b true y xs := by
    intro x hx
    induction hx with
    | start f => exact fun l => ⟨_, _, f, .cons l .stop⟩
    | step _ l m ih =>
      intro y ly
      obtain ⟨b, xs, fb, w⟩ := ih (g.flip l)
      exact ⟨b, _, fb, .cons ly (.cons (g.rev m) w)⟩
  constructor
  · rintro ind ⟨a,b,xs,fa,fb,w⟩
    suffices ∀ {s x ys}, Alt L M b s x ys →
        (if s then X F L M x else ∃ z, X F L M z ∧ L z x) → False from
      this w (.start fa)
    intro s x ys path
    induction path with
    | stop =>
      rintro ⟨z,hz,l⟩
      exact ind hz (.start fb) l
    | @cons s x y xs e _ ih =>
      cases s
      · rintro ⟨z,hz,l⟩
        exact ih (.step hz l e)
      · exact fun hx => ih ⟨x,hx,e⟩
  · intro no x y hx hy l
    induction hx generalizing y with
    | start f =>
      obtain ⟨b,xs,fb,w⟩ := finish hy l
      exact no ⟨_,b,xs,f,fb,w⟩
    | step _ e m ih => exact ih (.step hy (g.flip l) (g.rev m)) e


def Cross (L : V → V → Prop) (T : V → Prop) :=
  ∀ ⦃x y⦄, L x y → (T x ↔ ¬ T y)

variable {a b : V} {s : Bool} {xs : List V}

theorem phase (g : Link P F L M) (c : Cross L T) (w : Alt L M b s a xs) :
    (T a ↔ T b) ↔ s = false := by
  induction w with
  | stop => simp
  | @cons s x y ys e _ ih =>
    cases s
    · have h := c (g.sub e)
      simp at ih ⊢
      grind
    · have h := c e
      simp at ih ⊢
      grind

private theorem suffixAt (w : Alt L M b s a xs) {z} (hz : z ∈ xs) :
    ∃ t ys, Alt L M b t z ys ∧ ys.Sublist xs := by
  induction w with
  | stop =>
    simp at hz
    subst z
    exact ⟨_, _, .stop, .refl _⟩
  | @cons s x y ys e w ih =>
    rcases List.mem_cons.mp hz with rfl | tail
    · exact ⟨_, _, .cons e w, .refl _⟩
    · obtain ⟨t, zs, v, sub⟩ := ih tail
      exact ⟨t, zs, v, sub.cons _⟩

theorem shorten (g : Link P F L M) (c : Cross L T) (w : Alt L M b s a xs) :
    ∃ ys, Alt L M b s a ys ∧ ys.Nodup ∧ ys.Sublist xs := by
  classical
  induction w with
  | stop => exact ⟨_, .stop, by simp, .refl _⟩
  | @cons s x y xs e _ ih =>
    obtain ⟨ys, v, nd, sub⟩ := ih
    have full : Alt L M b s x (x :: ys) := .cons e v
    by_cases mem : x ∈ ys
    · obtain ⟨t, zs, u, cut⟩ := suffixAt v mem
      have eq := (phase g c u).symm.trans (phase g c full)
      have same : t = s := by cases t <;> cases s <;> simp_all
      subst t
      exact ⟨zs, u, nd.sublist cut, (cut.trans sub).cons _⟩
    · exact ⟨_, full, List.nodup_cons.mpr ⟨mem, nd⟩, sub.cons_cons _⟩


/-- Count one tip per pair of consecutive vertices, with a possible
unpaired vertex in the false phase. -/
private theorem countTips (g : Link P F L M) (c : Cross L T) [DecidablePred T]
    (w : Alt L M b s a xs) :
    let n := (xs.filter (fun x => decide (T x))).length
    if s then xs.length = 2*n
    else if T a then xs.length + 1 = 2*n else xs.length = 2*n + 1 := by
  induction w with
  | stop => by_cases h : T b <;> simp [h]
  | @cons s x y ys e _ ih =>
    have h : T x ↔ ¬ T y := c (by cases s; exact g.sub e; exact e)
    cases s <;> by_cases hy : T y <;> simp [h, hy] at ih ⊢ <;> omega

def Four (T : V → Prop) := ∃ labels : List V, labels.length ≤ 4 ∧ ∀ x, T x → x ∈ labels

theorem lengths (g : Link P F L M) (c : Cross L T) (four : Four T)
    (ind : Independent L F) (fa : F a) (fb : F b)
    (w : Alt L M b true a xs) (nd : xs.Nodup) :
    xs.length - 1 = 3 ∨ xs.length - 1 = 5 ∨ xs.length - 1 = 7 := by
  classical
  obtain ⟨labels, small, cover⟩ := four
  let tips := xs.filter (fun x => decide (T x))
  have cap : tips.length ≤ labels.length := by
    apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
    intro x hx
    exact cover x (of_decide_eq_true (List.mem_filter.mp hx).2)
  have even : xs.length = 2*tips.length := countTips g c w
  have long : 2 < xs.length := by
    cases w with
    | cons e tail =>
      cases tail with
      | stop => exact False.elim (ind fa fb e)
      | cons _ rest => cases rest <;> simp
  omega

def Short (F : V → Prop) (L M : V → V → Prop) :=
  ∃ a b xs, F a ∧ F b ∧ Alt L M b true a xs ∧ xs.Nodup ∧
    (xs.length - 1 = 3 ∨ xs.length - 1 = 5 ∨ xs.length - 1 = 7)

theorem criterion (g : Link P F L M) (c : Cross L T) (four : Four T)
    (ind : Independent L F) :
    (∃ U, Row P F L M U) ↔ ¬ Short F L M := by
  rw [row_iff g, walk_iff g]
  apply not_congr
  constructor
  · rintro ⟨x,y,zs,fx,fy,w⟩
    obtain ⟨ys,v,nd,_⟩ := shorten g c w
    exact ⟨x,y,ys,fx,fy,v,nd,lengths g c four ind fx fy v nd⟩
  · rintro ⟨x,y,zs,fx,fy,w,_⟩
    exact ⟨x,y,zs,fx,fy,w⟩


/-- It suffices to classify incident forced points. This leaves room for
an isolated bare contact that belongs to neither endpoint class. -/
theorem endpoints (g : Link P F L M) (c : Cross L T)
    {Old Tip : V → Prop}
    (classify : ∀ x y, F x → L x y → (T x → Tip x) ∧ (¬ T x → Old x))
    (fa : F a) (fb : F b) (w : Alt L M b true a xs) :
    (Old a ∧ Tip b) ∨ (Old b ∧ Tip a) := by
  have incident : ∀ {x ys}, Alt L M b true x ys → ∃ y, L b y := by
    suffices ∀ {t x ys}, Alt L M b t x ys → (t = false ∧ x = b) ∨ ∃ y, L b y by
      intro x ys v
      exact (this v).resolve_left (by simp)
    intro t x ys v
    induction v with
    | stop => exact .inl ⟨rfl,rfl⟩
    | @cons t x y ys e _ ih =>
      right
      rcases ih with ⟨_,rfl⟩ | done
      · exact ⟨x, g.flip (by cases t; exact g.sub e; exact e)⟩
      · exact done
  obtain ⟨y,edge⟩ := incident w
  have cb := classify _ _ fb edge
  have diff : ¬ (T a ↔ T b) := fun eq => Bool.noConfusion ((phase g c w).mp eq)
  cases w with
  | cons e _ =>
    have ca := classify _ _ fa e
    by_cases ta : T a
    · exact .inr ⟨cb.2 (fun tb => diff (iff_of_true ta tb)), ca.1 ta⟩
    · exact .inl ⟨ca.2 ta, cb.1 (Classical.byContradiction fun nb => diff (iff_of_false ta nb))⟩

section Adapter
variable (G : Graph V) (D : V → Prop) (r : V)

def contact (x : V) := D x ∧ G.adj r x
def edge (x y : V) := contact G D r x ∧ contact G D r y ∧ G.adj x y
def supported (x y : V) := edge G D r x y ∧ MarkedIn G D x y
def forced (partner x : V) :=
  contact G D r x ∧ (G.adj partner x ∨ ¬ MarkedIn G (fun _ => True) r x)

theorem adapter (partner : V) :
    Link (contact G D r) (forced G D r partner) (edge G D r) (supported G D r) := by
  have flip : ∀ {x y}, edge G D r x y → edge G D r y x :=
    fun e => ⟨e.2.1, e.1, G.symm e.2.2⟩
  refine ⟨fun f => f.1, fun e => e.1, flip, fun m => m.1, ?_⟩
  rintro x y ⟨e,xy,z,dz,xz,yz⟩
  exact ⟨flip e,G.symm xy,z,dz,yz,xz⟩

theorem incidentPartner {partner x y : V} (f : forced G D r partner x)
    (e : edge G D r x y) : G.adj partner x :=
  f.2.resolve_right fun bare => bare ⟨f.1.2,y,trivial,e.2.1.2,e.2.2⟩
end Adapter

namespace Examples
def chain (i j : Fin 4) := i.val + 1 = j.val ∨ j.val + 1 = i.val
def ends (i : Fin 4) := i = 0 ∨ i = 3
def middle (i j : Fin 4) := (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

theorem positive : Row (fun _ => True) ends chain (fun _ _ => False) ends := by
  refine ⟨fun _ _ => trivial, fun x fx => ⟨fx, ?_⟩, fun _ _ m => False.elim m⟩
  intro y fy
  unfold chain
  rcases fx with rfl | rfl <;> rcases fy with rfl | rfl <;> decide

theorem obstructed : ¬ ∃ U, Row (fun _ => True) ends chain middle U := by
  have g : Link (fun _ => True) ends chain middle := by
    refine ⟨fun _ => trivial, fun _ => trivial, fun e => Or.symm e, ?_, ?_⟩
    · rintro x y (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> unfold chain <;> decide
    · rintro x y (⟨h,k⟩ | ⟨h,k⟩)
      · exact .inr ⟨k,h⟩
      · exact .inl ⟨k,h⟩
  rw [row_iff g, walk_iff g]
  intro no
  apply no
  refine ⟨0,3,[0,1,2,3],.inl rfl,.inr rfl,?_⟩
  exact .cons (y := 1) (Or.inl rfl) (.cons (y := 2) (Or.inl ⟨rfl,rfl⟩)
    (.cons (Or.inl rfl) .stop))
end Examples

#print axioms forcedClosure
#print axioms build
#print axioms row_iff
#print axioms walk_iff
#print axioms shorten
#print axioms lengths
#print axioms criterion
#print axioms endpoints
#print axioms adapter
#print axioms incidentPartner
#print axioms Examples.positive
#print axioms Examples.obstructed
end Erdos151.Closure127
