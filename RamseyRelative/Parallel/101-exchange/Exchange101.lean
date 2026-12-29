prelude
import Init.Tactics
import Init.NotationExtra
import Init.Core
import Init.RCases

/-!
Simultaneous bare additions and recovery of a switched maximum independent
trace. All graphs and vertex subsets are predicates on the original labels.
-/

namespace RamseyRelative.Exchange101

variable {V : Type} {E F : V → V → Prop}

def Symmetric (E : V → V → Prop) := ∀ ⦃a b⦄, E a b → E b a

def Add (E F : V → V → Prop) (a b : V) := E a b ∨ F a b

def Legal (E F : V → V → Prop) :=
  ∀ ⦃a b⦄, F a b → ¬ E a b ∧ ∀ c, ¬ (Add E F a c ∧ Add E F b c)

def Safe (E : V → V → Prop) (W : V → Prop) :=
  ∀ ⦃a b⦄, W a → W b → E a b →
    (∃ c, E a c ∧ E b c) ∧ ∀ c, W c → ¬ (E a c ∧ E b c)

def Avoids (F : V → V → Prop) (W : V → Prop) :=
  ∀ ⦃a b⦄, W a → W b → ¬ F a b

/-- The zero, one and two additional sides tested at each proposed pair. -/
theorem joint (sF : Symmetric F)
    (far : ∀ ⦃a b⦄, F a b → ¬ E a b ∧ ∀ c, ¬ (E a c ∧ E b c))
    (row : ∀ ⦃a b c⦄, F a b → F a c → ¬ E b c)
    (tri : ∀ ⦃a b c⦄, F a b → F a c → ¬ F b c) :
    Legal E F := by
  intro a b f
  refine ⟨(far f).1, ?_⟩
  intro c h
  rcases h with ⟨u | u, v | v⟩
  · exact (far f).2 c ⟨u, v⟩
  · exact row (sF f) v u
  · exact row f u v
  · exact tri f u v

theorem old_support (sE : Symmetric E) (sF : Symmetric F) (h : Legal E F)
    {a b c : V} (ab : E a b) (ac : Add E F a c) (bc : Add E F b c) :
    E a c ∧ E b c := by
  rcases ac with ua | ua
  · rcases bc with ub | ub
    · exact ⟨ua, ub⟩
    · exact False.elim ((h ub).2 a ⟨.inl (sE ab), .inl (sE ua)⟩)
  · have cb : Add E F c b := by
      rcases bc with ub | ub
      · exact .inl (sE ub)
      · exact .inr (sF ub)
    exact False.elim ((h ua).2 b ⟨.inl ab, cb⟩)

/-- Recomputed safety is exactly filtering the original family. -/
theorem survivors (sE : Symmetric E) (sF : Symmetric F) (h : Legal E F)
    (W : V → Prop) :
    Safe (Add E F) W ↔ Safe E W ∧ Avoids F W := by
  constructor
  · intro hw
    constructor
    · intro a b wa wb ab
      have p := hw wa wb (.inl ab)
      obtain ⟨c, ac, bc⟩ := p.1
      exact ⟨⟨c, old_support sE sF h ab ac bc⟩,
        fun d wd z => p.2 d wd ⟨.inl z.1, .inl z.2⟩⟩
    · intro a b wa wb f
      obtain ⟨c, ac, bc⟩ := (hw wa wb (.inr f)).1
      exact (h f).2 c ⟨ac, bc⟩
  · rintro ⟨hw, av⟩ a b wa wb (ab | f)
    · obtain ⟨⟨c, ac, bc⟩, q⟩ := hw wa wb ab
      exact ⟨⟨c, .inl ac, .inl bc⟩,
        fun d wd z => q d wd (old_support sE sF h ab z.1 z.2)⟩
    · exact False.elim (av wa wb f)

/- For a maximum independent output U, two distinct replacements of one
point s cannot both miss the rest of U and be mutually nonadjacent. -/

def NoGain (E : V → V → Prop) (U : V → Prop) :=
  ∀ ⦃s t v⦄, U s → ¬ U t → ¬ U v → t ≠ v → ¬ E t v →
    (∀ a, U a → a ≠ s → ¬ E t a) →
    (∀ a, U a → a ≠ s → ¬ E v a) → False

def Inverse (E : V → V → Prop) (U : V → Prop) (s t : V) :=
  ¬ U t ∧ E s t ∧ ∀ a, U a → a ≠ s → ¬ E t a

variable [DecidableEq V]

theorem inverse_unique (tri : ∀ ⦃s t v⦄, E s t → E s v → ¬ E t v)
    {U : V → Prop} (m : NoGain E U) {s t v : V}
    (us : U s) (ht : Inverse E U s t) (hv : Inverse E U s v) :
    t = v := by
  match decEq t v with
  | isTrue e => exact e
  | isFalse ne => exact False.elim (m us ht.1 hv.1 ne (tri ht.2.1 hv.2.1) ht.2.2 hv.2.2)

/-- A description read backwards. The inserted set is recovered as I ∩ U.
Each original entry is either retained or an inverse of an inserted point.
Every such point has an inverse in the original trace. -/
def FromSwitch (E : V → V → Prop) (I U T : V → Prop) :=
  (∀ t, T t → (U t ∧ ¬ I t) ∨ ∃ s, I s ∧ U s ∧ Inverse E U s t) ∧
  (∀ t, U t → ¬ I t → T t) ∧
  ∀ s, I s → U s → ∃ t, T t ∧ Inverse E U s t

theorem recover (tri : ∀ ⦃s t v⦄, E s t → E s v → ¬ E t v)
    {I U T T' : V → Prop} (m : NoGain E U)
    (p : FromSwitch E I U T) (q : FromSwitch E I U T') :
    ∀ t, T t → T' t := by
  intro t ht
  rcases p.1 t ht with ⟨u, i⟩ | ⟨s, i, u, h⟩
  · exact q.2.1 t u i
  · obtain ⟨v, tv, hv⟩ := q.2.2 s i u
    exact (inverse_unique tri m u h hv).symm ▸ tv

#print axioms joint
#print axioms survivors
#print axioms inverse_unique
#print axioms recover

/-- Switching a subset B of occupied points into a missed trace T.
The last two conditions require nonempty disjoint neighbourhoods in T. -/
structure Switch (E : V → V → Prop) (I B T U : V → Prop) : Prop where
  sub : ∀ {s}, B s → I s
  missed : ∀ {t}, T t → ¬ I t
  independent : ∀ {t v}, T t → T v → ¬ E t v
  out : ∀ t, U t ↔ B t ∨ (T t ∧ ¬ ∃ s, B s ∧ E s t)
  meets : ∀ {s}, B s → ∃ t, T t ∧ E s t
  distinct : ∀ {s v t}, B s → B v → T t → E s t → E v t → v = s

omit [DecidableEq V] in
theorem backward {I B T U : V → Prop} (sE : Symmetric E)
    (p : Switch E I B T U)
    (split : ∀ t, (∃ s, B s ∧ E s t) ∨ ¬ ∃ s, B s ∧ E s t) :
    FromSwitch E I U T := by
  have inv {s t} (b : B s) (w : T t) (e : E s t) : Inverse E U s t := by
    refine ⟨?_, e, ?_⟩
    · intro ut
      rcases (p.out t).mp ut with v | v
      · exact p.missed w (p.sub v)
      · exact v.2 ⟨s, b, e⟩
    · intro v uv ne tv
      rcases (p.out v).mp uv with z | z
      · exact ne (p.distinct b z w e (sE tv))
      · exact p.independent w z.1 tv
  refine ⟨?_, ?_, ?_⟩
  · intro t w
    rcases split t with ⟨s, b, e⟩ | h
    · exact .inr ⟨s, p.sub b, (p.out s).mpr (.inl b), inv b w e⟩
    · exact .inl ⟨(p.out t).mpr (.inr ⟨w, h⟩), p.missed w⟩
  · intro t u n
    rcases (p.out t).mp u with b | w
    · exact False.elim (n (p.sub b))
    · exact w.1
  · intro s i u
    rcases (p.out s).mp u with b | w
    · obtain ⟨t, z, e⟩ := p.meets b
      exact ⟨t, z, inv b z e⟩
    · exact False.elim (p.missed w.1 i)

#print axioms backward

end RamseyRelative.Exchange101
