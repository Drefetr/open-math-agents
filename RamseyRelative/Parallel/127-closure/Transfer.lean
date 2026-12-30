import Closure
import JointRepair

namespace Erdos151.Closure127.Two
open Erdos151.Return78 Erdos151.JointRepair

variable {V : Type}

structure Arm (V : Type) where
  y : V
  l : V
  v : V
  w : V
  r : V
  c : V

def base (p : Arm V) := [p.y, p.l, p.v]
def paid (p : Arm V) (z : V) := z ∈ base p ∨ z = p.w
def roots (p : Arm V) (z : V) := paid p z ∨ z = p.r
def H (G : Graph V) (D : V → Prop) (p : Arm V) (x : V) :=
  D x ∧ G.adj p.v x ∧ G.adj p.w x

/-- The paid tests are on ambient edges, including pairs that could
acquire new witnesses after copying. -/
structure Frame (G : Graph V) (D : V → Prop) (p : Arm V) : Prop where
  free : NoFour G (fun _ => True)
  vw : G.adj p.v p.w
  distinct : (p.r :: p.w :: base p).Nodup
  outside : ∀ z, roots p z → ¬ D z
  safe : Safe G (roots p)
  marked : ∀ z x, paid p z → D x → G.adj z x → MarkedIn G (fun _ => True) z x
  single : ∀ z x y, paid p z → D x → D y → ¬ Triangle G z x y
  crossing : ∀ z t x, paid p z → paid p t → D x → Triangle G z t x →
    (z = p.w ∨ t = p.w) ∧ H G D p x
  extra : ∀ z x, paid p z → D x → Triangle G p.r z x → G.adj p.c x

abbrev Fits (G : Graph V) (D : V → Prop) (p : Arm V) (U : V → Prop) :=
  Row (contact G D p.r) (forced G D p.r p.c) (edge G D p.r) (supported G D p.r) U

def sites : Graph Bool where
  adj := fun _ _ => False
  symm := fun e => e
  loopless := fun _ e => e

def rows (G : Graph V) (D : V → Prop) (p : Arm V) (U : V → Prop) : Bool → V → Prop
  | false => H G D p
  | true => U

def edit (G : Graph V) (D : V → Prop) (p : Arm V) (U : V → Prop) :=
  output G sites (rows G D p U)

def back (p : Arm V) : Sum V Bool → V
  | .inl x => x
  | .inr false => p.w
  | .inr true => p.r

variable {G : Graph V} {D U : V → Prop} {p : Arm V} {S : Sum V Bool → Prop}

theorem hom (u : Fits G D p U) {a b} (e : (edit G D p U).adj a b) :
    G.adj (back p a) (back p b) := by
  rcases a with x|(_|_) <;> rcases b with y|(_|_)
  · exact e
  · exact G.symm (show H G D p x from e).2.2
  · exact G.symm (u.inside x e).2
  · exact (show H G D p y from e).2.2
  · exact False.elim e
  · exact False.elim e
  · exact (u.inside y e).2
  · exact False.elim e
  · exact False.elim e

theorem free (f : Frame G D p) (u : Fits G D p U) :
    NoFour (edit G D p U) (domain D) := by
  intro a b c d _ _ _ _ ab ac ad bc bd cd
  exact f.free _ _ _ _ trivial trivial trivial trivial
    (hom u ab) (hom u ac) (hom u ad) (hom u bc) (hom u bd) (hom u cd)

def Old (S : Sum V Bool → Prop) (x : V) := S (.inl x)

theorem project (u : Fits G D p U) (ok : SafeIn (edit G D p U) (domain D) S) :
    Safe G (Old S) := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro x y hx hy e
    obtain ⟨_,z,_,xz,yz⟩ := ok.2.1 (.inl x) (.inl y) hx hy e
    exact ⟨e,back p z,trivial,hom u xz,hom u yz⟩
  · rintro x y z hx hy hz ⟨a,b,c⟩
    exact ok.2.2 (.inl x) (.inl y) (.inl z) hx hy hz ⟨a,b,c⟩

theorem independentH (f : Frame G D p) : Independent G.adj (H G D p) := by
  intro x y hx hy xy
  exact f.free p.v p.w x y trivial trivial trivial trivial f.vw
    hx.2.1 hy.2.1 hx.2.2 hy.2.2 xy

theorem avoidH (f : Frame G D p) (ok : SafeIn (edit G D p U) (domain D) S)
    (hs : S (.inr false)) {x} (hx : Old S x) (h : H G D p x) : False := by
  obtain ⟨_,z,_,sz,xz⟩ := ok.2.1 (.inr false) (.inl x) hs hx h
  cases z with
  | inr => exact sz
  | inl => exact independentH f h sz xz

theorem avoidIso (u : Fits G D p U) (ok : SafeIn (edit G D p U) (domain D) S)
    (hs : S (.inr true)) {x} (hx : Old S x) (i : Iso (edge G D p.r) U x) : False := by
  obtain ⟨_,z,_,sz,xz⟩ := ok.2.1 (.inr true) (.inl x) hs hx i.1
  cases z with
  | inr => exact sz
  | inl z => exact i.2 z sz ⟨u.inside x i.1,u.inside z sz,xz⟩

theorem noLink (f : Frame G D p) (u : Fits G D p U)
    (ok : SafeIn (edit G D p U) (domain D) S) (hs : S (.inr true))
    {x y} (hx : Old S x) (hy : Old S y) (t : Triangle G p.r x y) : False := by
  have e : edge G D p.r x y :=
    ⟨⟨ok.1 (.inl x) hx,t.1⟩,⟨ok.1 (.inl y) hy,t.2.1⟩,t.2.2⟩
  have out : ¬ (U x ∧ U y) := fun h =>
    ok.2.2 (.inr true) (.inl x) (.inl y) hs hx hy ⟨h.1,h.2,t.2.2⟩
  obtain ⟨_,z,dz,xz,yz⟩ := ok.2.1 (.inl x) (.inl y) hx hy t.2.2
  rcases z with z|(_|_)
  · exact (u.pair x y ⟨e,t.2.2,z,dz,xz,yz⟩ out).elim
      (avoidIso u ok hs hx) (avoidIso u ok hs hy)
  · exact independentH f xz yz t.2.2
  · exact out ⟨xz,yz⟩


def Pick (p : Arm V) (S : Sum V Bool → Prop) (z : V) :=
  (paid p z ∧ (z = p.w → S (.inr false))) ∨ (z = p.r ∧ S (.inr true))

theorem restore (f : Frame G D p) (u : Fits G D p U)
    (ok : SafeIn (edit G D p U) (domain D) S) :
    Safe G (fun x => Old S x ∨ Pick p S x) := by
  have old := project u ok
  have sub : ∀ x, Pick p S x → roots p x :=
    fun _ h => h.elim (fun a => .inl a.1) (fun b => .inr b.1)
  have inside : ∀ x, Old S x → D x := fun x h => ok.1 (.inl x) h
  have spoke : ∀ z x, Pick p S z → Old S x → G.adj z x →
      MarkedIn G (fun _ => True) z x := by
    rintro z x (h|⟨rfl,hs⟩) hx e
    · exact f.marked z x h.1 (inside _ hx) e
    · exact Classical.byContradiction fun bare => avoidIso u ok hs hx
        (u.forced x ⟨⟨inside _ hx,e⟩,.inr bare⟩)
  have one : ∀ z x y, Pick p S z → Old S x → Old S y → ¬ Triangle G z x y := by
    rintro z x y (h|⟨rfl,hs⟩) hx hy
    · exact f.single z x y h.1 (inside _ hx) (inside _ hy)
    · exact noLink f u ok hs hx hy
  have extra : ∀ z x, paid p z → S (.inr true) → Old S x → ¬ Triangle G p.r z x := by
    intro z x hz hs hx t
    exact avoidIso u ok hs hx (u.forced x
      ⟨⟨inside _ hx,t.2.1⟩,.inl (f.extra z x hz (inside _ hx) t)⟩)
  have two : ∀ z t x, Pick p S z → Pick p S t → Old S x → ¬ Triangle G z t x := by
    rintro z t x (hz|⟨rfl,hs⟩) (ht|⟨rfl,hts⟩) hx tri
    · obtain ⟨hit,h⟩ := f.crossing z t x hz.1 ht.1 (inside _ hx) tri
      exact avoidH f ok (hit.elim hz.2 ht.2) hx h
    · exact extra z x hz.1 hts hx ⟨G.symm tri.1,tri.2.2,tri.2.1⟩
    · exact extra t x ht.1 hs hx tri
    · exact G.loopless _ tri.1
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · rintro x y (hx|hx) (hy|hy) e
    · exact old.2.1 _ _ hx hy e
    · obtain ⟨_,z,hz,yz,xz⟩ := spoke y x hy hx (G.symm e)
      exact ⟨e,z,hz,xz,yz⟩
    · exact spoke x y hx hy e
    · exact f.safe.2.1 _ _ (sub _ hx) (sub _ hy) e
  · rintro x y z (hx|hx) (hy|hy) (hz|hz) ⟨a,b,c⟩
    · exact old.2.2 _ _ _ hx hy hz ⟨a,b,c⟩
    · exact one _ _ _ hz hx hy ⟨G.symm b,G.symm c,a⟩
    · exact one _ _ _ hy hx hz ⟨G.symm a,c,b⟩
    · exact two _ _ _ hy hz hx ⟨c,G.symm a,G.symm b⟩
    · exact one _ _ _ hx hy hz ⟨a,b,c⟩
    · exact two _ _ _ hx hz hy ⟨b,a,G.symm c⟩
    · exact two _ _ _ hx hy hz ⟨a,b,c⟩
    · exact f.safe.2.2 _ _ _ (sub _ hx) (sub _ hy) (sub _ hz) ⟨a,b,c⟩

def Cap {A : Type} (K : Graph A) (E : A → Prop) (n : Nat) :=
  ∀ l : List A, l.Nodup → SafeIn K E (fun x => x ∈ l) → l.length ≤ n

private theorem mapND {A B : Type} (m : A → B) {l : List A} (nd : l.Nodup)
    (inj : ∀ a b, a ∈ l → b ∈ l → m a = m b → a = b) : (l.map m).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun ha hb ne eq => ne (inj _ _ ha hb eq)) nd)

theorem liftSelection (f : Frame G D p) (u : Fits G D p U)
    {l : List (Sum V Bool)} (nd : l.Nodup)
    (ok : SafeIn (edit G D p U) (domain D) (fun x => x ∈ l)) :
    (base p ++ l.map (back p)).Nodup ∧ Safe G (fun x => x ∈ base p ++ l.map (back p)) := by
  obtain ⟨nr,rest⟩ := List.nodup_cons.mp f.distinct
  obtain ⟨nw,nb⟩ := List.nodup_cons.mp rest
  have rwNe : p.r ≠ p.w := fun e => nr (List.mem_cons.mpr (.inl e))
  have rb : p.r ∉ base p := fun h => nr (List.mem_cons.mpr (.inr h))
  have dw := f.outside p.w (.inl (.inr rfl))
  have dr := f.outside p.r (.inr rfl)
  have old : ∀ x, Sum.inl x ∈ l → D x := fun x h => ok.1 (.inl x) h
  constructor
  · refine List.nodup_append.mpr ⟨nb,mapND _ nd ?_,?_⟩
    · rintro (x|(_|_)) (y|(_|_)) hx hy eq <;> simp [back] at eq ⊢ <;> grind
    · intro x hx y hy eq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      rcases a with z|(_|_) <;> simp [back] at eq
      · exact f.outside x (.inl (.inl hx)) (eq ▸ old z ha)
      · exact nw (eq ▸ hx)
      · exact rb (eq ▸ hx)
  · have h := restore f u ok
    have sub : ∀ x, x ∈ base p ++ l.map (back p) → Old (fun z => z ∈ l) x ∨
        Pick p (fun z => z ∈ l) x := by
      intro x hx
      rcases List.mem_append.mp hx with b|m
      · exact .inr (.inl ⟨.inl b,fun e => False.elim (nw (e ▸ b))⟩)
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      rcases a with z|(_|_)
      · exact .inl ha
      · exact .inr (.inl ⟨.inr rfl,fun _ => ha⟩)
      · exact .inr (.inr ⟨rfl,ha⟩)
    exact ⟨fun _ _ => trivial,fun _ _ x y => h.2.1 _ _ (sub _ x) (sub _ y),
      fun _ _ _ x y z => h.2.2 _ _ _ (sub _ x) (sub _ y) (sub _ z)⟩


def Enum {A : Type} (E : A → Prop) (l : List A) :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ E x

def labels (l : List V) : List (Sum V Bool) :=
  .inr false :: .inr true :: l.map Sum.inl

theorem enumerate {l : List V} (d : Enum D l) :
    Enum (domain D : Sum V Bool → Prop) (labels l) ∧ (labels l).length = l.length + 2 := by
  have nd := mapND (Sum.inl (β := Bool)) d.1 (by simp)
  refine ⟨⟨?_,?_⟩, by simp [labels]⟩
  · simp [labels,nd]
  · rintro (x|(_|_)) <;> simp [labels,domain,d.2]

theorem transfer (f : Frame G D p) (u : Fits G D p U)
    {C : Nat} (bound : Cap G (fun _ => True) C) {l : List V} (d : Enum D l) :
    Enum (domain D : Sum V Bool → Prop) (labels l) ∧
    (labels l).length = l.length + 2 ∧ NoFour (edit G D p U) (domain D) ∧
    Cap (edit G D p U) (domain D) (C - 3) := by
  refine ⟨(enumerate d).1,(enumerate d).2,free f u,?_⟩
  intro a nd ok
  obtain ⟨distinct,safe⟩ := liftSelection f u nd ok
  have h := bound _ distinct safe
  simp only [List.length_append,List.length_map,base,List.length_cons,List.length_nil] at h
  omega

/-- Smaller-cap induction is used only for an order bound on enumerated
induced domains. No minimality of the new graph is needed. -/
def Comparison (k m : Nat) :=
  ∀ (A : Type) (K : Graph A) (E : A → Prop) (a : List A),
    Enum E a → NoFour K E → Cap K E k → a.length ≤ m

theorem obstruction (f : Frame G D p)
    {C m : Nat} (bound : Cap G (fun _ => True) C) {l : List V} (d : Enum D l)
    (smaller : Comparison (C - 3) m) (large : m < l.length + 2)
    {T : V → Prop} (cross : Cross (edge G D p.r) T) (four : Four T)
    (ind : Independent (edge G D p.r) (forced G D p.r p.c)) :
    Short (forced G D p.r p.c) (edge G D p.r) (supported G D p.r) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨U,u⟩ := (criterion (adapter G D p.r p.c) cross four ind).mpr no
  obtain ⟨en,len,k4,cap⟩ := transfer f u bound d
  have h := smaller _ _ _ _ en k4 cap
  omega

theorem forcedIndependent (f : Frame G D p) (rc : G.adj p.r p.c) :
    Independent (edge G D p.r) (forced G D p.r p.c) := by
  intro x y hx hy e
  have cx := incidentPartner G D p.r hx e
  have cy := incidentPartner G D p.r hy ((adapter G D p.r p.c).flip e)
  exact f.free p.r p.c x y trivial trivial trivial trivial rc
    hx.1.2 hy.1.2 cx cy e.2.2

/-- Regression case. With no forced contacts the full link can be copied,
even when the new site completes a triangle. -/
theorem adjacentExample (none : ∀ x, ¬ forced G D p.r p.c x)
    {x y} (e : edge G D p.r x y) :
    Fits G D p (contact G D p.r) ∧
    Triangle (edit G D p (contact G D p.r)) (.inr true) (.inl x) (.inl y) := by
  refine ⟨⟨fun _ h => h,fun z h => False.elim (none z h),?_⟩,e.1,e.2.1,e.2.2⟩
  exact fun _ _ m out => False.elim (out ⟨m.1.1,m.1.2.1⟩)

theorem gap13 (f : Frame G D p)
    {C : Nat} (bound : Cap G (fun _ => True) C) {l : List V} (d : Enum D l)
    (M : Nat → Nat) (smaller : Comparison (C - 3) (M (C - 3)))
    (order : l.length + 15 = M C + 1) (gap : 13 ≤ M C - M (C - 3))
    {T : V → Prop} (cross : Cross (edge G D p.r) T) (four : Four T)
    (rc : G.adj p.r p.c) :
    Short (forced G D p.r p.c) (edge G D p.r) (supported G D p.r) :=
  obstruction f bound d smaller (by omega) cross four (forcedIndependent f rc)

#print axioms hom
#print axioms free
#print axioms project
#print axioms independentH
#print axioms avoidH
#print axioms avoidIso
#print axioms noLink
#print axioms restore
#print axioms liftSelection
#print axioms enumerate
#print axioms transfer
#print axioms obstruction
#print axioms forcedIndependent
#print axioms adjacentExample
#print axioms gap13
end Erdos151.Closure127.Two
