prelude
import Init.Data.List.Basic
import Init.Classical
import Init.RCases
import Init.Tactics

/-!
# Surviving records and private support

Standalone. Sets are predicates on the host. A size-k set has a list of
k distinct elements enumerating it. The edge index uses the unordered
pair itself, so each expansion chooses just one witness per edge.
-/

namespace Erdos151.RamseyRelative.Support99

variable {V : Type}

abbrev Dom (V : Type) := V → Prop

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  loopless : ∀ a, ¬ adj a a

def Sub (A U : Dom V) := ∀ v, A v → U v
def Off (U X : Dom V) : Dom V := fun v => U v ∧ ¬ X v
def Without (X : Dom V) (x : V) : Dom V := fun v => X v ∧ v ≠ x
def Meets (X T : Dom V) := ∃ v, X v ∧ T v
def Hits (F : Dom V → Prop) (X : Dom V) := ∀ T, F T → Meets X T
def Size (A : Dom V) (k : Nat) :=
  ∃ l : List V, l.Nodup ∧ l.length = k ∧ ∀ v, v ∈ l ↔ A v

variable (G : Graph V)

def Witness (R : Dom V) (a b : V) :=
  ∃ w, R w ∧ G.adj w a ∧ G.adj w b

def Paid (R A : Dom V) :=
  ∀ a b, A a → A b → G.adj a b → Witness G R a b

def Clear (A : Dom V) :=
  ∀ a b w, A a → A b → A w → G.adj a b → G.adj w a → G.adj w b → False

def Safe (R A : Dom V) := Sub A R ∧ Paid G R A ∧ Clear G A

/-- The intrinsic safe cap is strictly less than k. -/
def Below (R : Dom V) (k : Nat) :=
  ∀ l : List V, l.Nodup → l.length = k → ¬ Safe G R (fun v => v ∈ l)

def Edges (A : Dom V) :=
  {P : Dom V // ∃ a b, A a ∧ A b ∧ G.adj a b ∧ P = fun v => v = a ∨ v = b}

def Expansion (U A T : Dom V) :=
  ∃ f : Edges G A → V,
    (∀ e, U (f e) ∧ ∀ v, e.val v → G.adj (f e) v) ∧
    (∀ v, T v ↔ A v ∨ ∃ e, f e = v)

variable {G} {U A T X D R : Dom V} {k : Nat} {x : V}

/-- Exact survival of an individual triangle-free exterior. -/
theorem survives (inside : Sub A U) (clear : Clear G A) :
    Safe G (Off U X) A ↔ ∃ T, Expansion G U A T ∧ ¬ Meets X T := by
  constructor
  · intro safe
    have chooseEdge : ∀ e : Edges G A,
        ∃ w, Off U X w ∧ ∀ v, e.val v → G.adj w v := by
      rintro ⟨_, a, b, ha, hb, ab, rfl⟩
      obtain ⟨w, hw, wa, wb⟩ := safe.2.1 a b ha hb ab
      refine ⟨w, hw, ?_⟩
      rintro _ (rfl|rfl)
      · exact wa
      · exact wb
    let f := fun e => Classical.choose (chooseEdge e)
    have valid : ∀ e, Off U X (f e) ∧ ∀ v, e.val v → G.adj (f e) v :=
      fun e => Classical.choose_spec (chooseEdge e)
    refine ⟨fun v => A v ∨ ∃ e, f e = v,
      ⟨f, fun e => ⟨(valid e).1.1, (valid e).2⟩, fun _ => Iff.rfl⟩, ?_⟩
    rintro ⟨v, hx, ha|⟨e,rfl⟩⟩
    · exact (safe.1 v ha).2 hx
    · exact (valid e).1.2 hx
  · rintro ⟨T, ⟨f, valid, shape⟩, miss⟩
    have avoid : ∀ v, T v → ¬ X v := fun v ht hx => miss ⟨v, hx, ht⟩
    refine ⟨fun v h => ⟨inside v h, avoid v ((shape v).mpr (.inl h))⟩, ?_, clear⟩
    intro a b ha hb ab
    let e : Edges G A := ⟨fun v => v = a ∨ v = b, a, b, ha, hb, ab, rfl⟩
    exact ⟨f e, ⟨(valid e).1, avoid _ ((shape _).mpr (.inr ⟨e,rfl⟩))⟩,
      (valid e).2 a (.inl rfl), (valid e).2 b (.inr rfl)⟩

variable (G)

/-- Off the centres and their exterior bare rows. -/
def Exterior (D : Dom V) : Dom V := fun v =>
  ¬ D v ∧ ∀ d, D d → G.adj d v → Witness G (fun _ => True) d v

/-- The enlarged records allow one-centre triangles. -/
def Record (D U : Dom V) (k : Nat) (A : Dom V) :=
  Size A k ∧ Sub A U ∧ Clear G A ∧ Paid G (fun _ => True) (fun v => D v ∨ A v)

def LinkFree (D A : Dom V) :=
  ∀ a b d, A a → A b → D d → G.adj a b → G.adj d a → G.adj d b → False

def Broad (D U : Dom V) (k : Nat) (T : Dom V) :=
  ∃ A, Record G D U k A ∧ Expansion G U A T

def Triple (D U T : Dom V) :=
  ∃ a b w d, U a ∧ U b ∧ U w ∧ D d ∧ G.adj a b ∧ G.adj d a ∧ G.adj d b ∧
    G.adj w a ∧ G.adj w b ∧ (∀ v, T v ↔ v = a ∨ v = b ∨ v = w)

def Joint (D U : Dom V) (k : Nat) (T : Dom V) :=
  (∃ A, Record G D U k A ∧ LinkFree G D A ∧ Expansion G U A T) ∨ Triple G D U T

variable {G}

theorem joint_hits_broad (hit : Hits (Joint G D U k) X) : Hits (Broad G D U k) X := by
  rintro T ⟨A, recd, exp⟩
  apply Classical.byContradiction
  intro miss
  have safe := (survives recd.2.1 recd.2.2.1).mpr ⟨T, exp, miss⟩
  have free : LinkFree G D A := by
    intro a b d ha hb hd ab da db
    obtain ⟨w, hw, wa, wb⟩ := safe.2.1 a b ha hb ab
    obtain ⟨v, hx, eq⟩ := hit (fun v => v = a ∨ v = b ∨ v = w)
      (.inr ⟨a,b,w,d,recd.2.1 a ha,recd.2.1 b hb,hw.1,hd,ab,da,db,wa,wb,fun _ => Iff.rfl⟩)
    rcases eq with rfl|rfl|rfl
    · exact (safe.1 _ ha).2 hx
    · exact (safe.1 _ hb).2 hx
    · exact hw.2 hx
  exact miss (hit T (.inl ⟨A, recd, free, exp⟩))

private theorem as_record (roots : Paid G (fun _ => True) D)
    (ext : Sub U (Exterior G D)) (size : Size A k) (safe : Safe G (Off U X) A) :
    Record G D U k A := by
  have sub : Sub A U := fun v ha => (safe.1 v ha).1
  refine ⟨size, sub, safe.2.2, ?_⟩
  rintro a b (da|ha) (db|hb) ab
  · exact roots a b da db ab
  · exact (ext b (sub b hb)).2 a da ab
  · obtain ⟨w, _, wb, wa⟩ := (ext a (sub a ha)).2 b db (G.symm ab)
    exact ⟨w, trivial, wa, wb⟩
  · obtain ⟨w, _, wa, wb⟩ := safe.2.1 a b ha hb ab
    exact ⟨w, trivial, wa, wb⟩

theorem below_iff :
    Below G R k ↔ ∀ A, Size A k → ¬ Safe G R A := by
  constructor
  · rintro low A ⟨l, nd, len, eq⟩
    rw [← show (fun v => v ∈ l) = A from funext fun v => propext (eq v)]
    exact low l nd len
  · exact fun h l nd len => h _ ⟨l, nd, len, fun _ => Iff.rfl⟩

/-- Adding the single-centre defects in place of triple obligations gives
an exact test for the cap. -/
theorem broad_iff (roots : Paid G (fun _ => True) D) (ext : Sub U (Exterior G D)) :
    Hits (Broad G D U k) X ↔ Below G (Off U X) k := by
  constructor
  · intro hit
    apply below_iff.mpr
    intro A size safe
    have recd := as_record roots ext size safe
    obtain ⟨T, exp, miss⟩ := (survives recd.2.1 recd.2.2.1).mp safe
    exact miss (hit T ⟨A, recd, exp⟩)
  · rintro low T ⟨A, recd, exp⟩
    apply Classical.byContradiction
    intro miss
    exact below_iff.mp low A recd.1 ((survives recd.2.1 recd.2.2.1).mpr ⟨T, exp, miss⟩)

/-- A joint hit suffices. Take k = C + 1 - |D|. -/
theorem joint_drop (roots : Paid G (fun _ => True) D) (ext : Sub U (Exterior G D))
    (hit : Hits (Joint G D U k) X) : Below G (Off U X) k :=
  (broad_iff roots ext).mp (joint_hits_broad hit)

def PrivateAt (X T : Dom V) (x : V) := ∀ v, X v ∧ T v ↔ v = x

private theorem private_of_miss (hit : Meets X T)
    (miss : ¬ Meets (Without X x) T) : PrivateAt X T x := by
  have only : ∀ v, X v → T v → v = x := by
    intro v hv ht
    exact Classical.byContradiction fun ne => miss ⟨v, ⟨hv,ne⟩, ht⟩
  obtain ⟨z, hz, ht⟩ := hit
  intro v
  constructor
  · exact fun h => only v h.1 h.2
  · intro eq
    rw [eq, ← only z hz ht]
    exact ⟨hz, ht⟩

/-- Applies to either family. For the joint test the private member
may be just a triple. -/
theorem essential_point {F : Dom V → Prop} (hit : Hits F X)
    (essential : ¬ Hits F (Without X x)) : ∃ T, F T ∧ PrivateAt X T x := by
  apply Classical.byContradiction
  intro no
  apply essential
  intro T mem
  exact Classical.byContradiction fun miss =>
    no ⟨T, mem, private_of_miss (hit T mem) miss⟩

/-- Every safe k-set after reopening x admits a private expanded record.
Here the exterior may have a single-centre conflict. -/
theorem private_expansion (roots : Paid G (fun _ => True) D)
    (ext : Sub U (Exterior G D)) (low : Below G (Off U X) k)
    (size : Size A k) (safe : Safe G (Off U (Without X x)) A) :
    Record G D U k A ∧ ∃ T, Expansion G U A T ∧ PrivateAt X T x := by
  have recd := as_record roots ext size safe
  obtain ⟨T, exp, miss⟩ := (survives recd.2.1 recd.2.2.1).mp safe
  have hit := (broad_iff roots ext).mpr low
  exact ⟨recd, T, exp, private_of_miss (hit T ⟨A, recd, exp⟩) miss⟩

/-- A selected edge becoming bare on the common remainder. -/
def Lost (G : Graph V) (R : Dom V) (a b : V) :=
  G.adj a b ∧ ¬ Witness G R a b

private theorem back {v : V} (hv : Off U (Without X x) v) (ne : v ≠ x) :
    Off U X v := ⟨hv.1, fun h => hv.2 ⟨h,ne⟩⟩

theorem sole_support {a b : V} (safe : Safe G (Off U (Without X x)) A)
    (ha : A a) (hb : A b) (lost : Lost G (Off U X) a b) :
    G.adj x a ∧ G.adj x b := by
  obtain ⟨w, hw, wa, wb⟩ := safe.2.1 a b ha hb lost.1
  rcases Classical.em (w = x) with eq | eq
  · exact eq ▸ And.intro wa wb
  exact False.elim (lost.2 ⟨w, back hw eq, wa, wb⟩)

/-- Exact test for subsets of one lift on the common remainder.
After omitting x the only further requirement is to cover the lost edges. -/
theorem trace_iff {Y : Dom V} (hx : X x) (safe : Safe G (Off U (Without X x)) A)
    (sub : Sub Y A) :
    Safe G (Off U X) Y ↔
      ¬ Y x ∧ ∀ a b, Y a → Y b → ¬ Lost G (Off U X) a b := by
  constructor
  · intro h
    exact ⟨fun y => (h.1 x y).2 hx, fun a b ha hb e => e.2 (h.2.1 a b ha hb e.1)⟩
  · rintro ⟨out, cover⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hy
      exact back (safe.1 v (sub v hy)) (fun eq => out (eq ▸ hy))
    · intro a b ha hb ab
      exact Classical.byContradiction fun h => cover a b ha hb ⟨ab,h⟩
    · intro a b c ha hb hc
      exact safe.2.2 a b c (sub a ha) (sub b hb) (sub c hc)

/-- Selecting x permits plain deletion. If x is unselected, at least
one edge of the lift has x as its only witness on the enlargement. -/
theorem lift_cases (hx : X x) (low : Below G (Off U X) k)
    (size : Size A k) (safe : Safe G (Off U (Without X x)) A) :
    (A x ∧ Safe G (Off U X) (Without A x)) ∨
    (¬ A x ∧ ∃ a b, A a ∧ A b ∧ Lost G (Off U X) a b ∧ G.adj x a ∧ G.adj x b) := by
  rcases Classical.em (A x) with ax | ax
  · refine .inl ⟨ax, (trace_iff (Y := Without A x) hx safe (fun _ h => h.1)).mpr
      ⟨fun h => h.2 rfl, ?_⟩⟩
    intro a b ha hb lost
    obtain ⟨xa, xb⟩ := sole_support safe ha.1 hb.1 lost
    exact safe.2.2 a b x ha.1 hb.1 ax lost.1 xa xb
  · refine .inr ⟨ax, ?_⟩
    apply Classical.byContradiction
    intro none
    apply below_iff.mp low A size
    apply (trace_iff hx safe (fun _ h => h)).mpr
    refine ⟨ax, ?_⟩
    intro a b ha hb lost
    exact none ⟨a, b, ha, hb, lost, sole_support safe ha hb lost⟩

#print axioms survives
#print axioms joint_hits_broad
#print axioms broad_iff
#print axioms joint_drop
#print axioms essential_point
#print axioms private_expansion
#print axioms sole_support
#print axioms trace_iff
#print axioms lift_cases

end Erdos151.RamseyRelative.Support99
