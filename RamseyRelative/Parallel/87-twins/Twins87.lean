import Init

/-!
Independent contacts over a core, with another layer of independent twins
complete to the contacts. Safety lists the possible forbidden pairs and
triangles in this three-part graph. The core relation is unchanged.
-/
namespace Twins87

variable {T X I : Type}

def Triangle (e : T → T → Prop) (a b c : T) : Prop :=
  e a b ∧ e a c ∧ e b c

def Core (e : T → T → Prop) : Prop :=
  (∀ a, ¬ e a a) ∧ (∀ a b, e a b → e b a) ∧
  ∀ a b c d, Triangle e a b c → e a d → e b d → e c d → False

def Free (e : T → T → Prop) (R : X → T → Prop) : Prop :=
  Core e ∧ ∀ x a b c, Triangle e a b c → R x a → R x b → R x c → False

/-- Triangle support for a core edge, with all contacts available. -/
def Support (e : T → T → Prop) (R : X → T → Prop) (a b : T) : Prop :=
  (∃ c, e a c ∧ e b c) ∨ ∃ x, R x a ∧ R x b

def Spoke (e : T → T → Prop) (r : T → Prop) (a : T) : Prop :=
  ∃ b, e a b ∧ r b

structure Safe (e : T → T → Prop) (R : X → T → Prop)
    (q : List T) (w : List X) : Prop where
  coreDistinct : q.Nodup
  contactsDistinct : w.Nodup
  coreTriangles : ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, Triangle e a b c → False
  corePairs : ∀ a ∈ q, ∀ b ∈ q, e a b → Support e R a b
  triangles : ∀ x ∈ w, ∀ a ∈ q, ∀ b ∈ q, e a b → R x a → R x b → False
  spokes : ∀ x ∈ w, ∀ a ∈ q, R x a → Spoke e (R x) a

/-- The b chosen twins conflict exactly with the contacts. -/
def Cap (e : T → T → Prop) (R : X → T → Prop) (y C : Nat) : Prop :=
  ∀ q w, Safe e R q w → ∀ b ≤ y, (0 < b → w = []) →
    q.length + w.length + b ≤ C

/-- New rows may restore support for a previously marked core pair. -/
structure Rows (e : T → T → Prop) (R : X → T → Prop)
    (U : I → T → Prop) : Prop where
  noTriangle : ∀ i a b c, Triangle e a b c → U i a → U i b → U i c → False
  paid : ∀ i a b, e a b → U i a → U i b → Support e R a b

/-- A selected i permits the old x to return. The link test uses all the
final rows U when recomputing support. -/
structure Represents (e : T → T → Prop) (R : X → T → Prop)
    (U : I → T → Prop) (i : I) (x : X) : Prop where
  bare : ∀ a, R x a → ¬ Spoke e (R x) a → U i a ∧ ¬ Spoke e (U i) a
  link : ∀ a b, e a b → R x a → R x b → Support e U a b →
    (U i a ∧ U i b) ∨ (U i a ∧ ¬ Spoke e (U i) a) ∨
      (U i b ∧ ¬ Spoke e (U i) b)

variable {e : T → T → Prop} {R : X → T → Prop} {U : I → T → Prop}
variable {y C j : Nat}

theorem returnLabels (rows : Rows e R U) {q : List T} {l : List I}
    (h : Safe e U q l) {w : List X} (hw : w.Nodup)
    (cover : ∀ x ∈ w, ∃ i ∈ l, Represents e R U i x) : Safe e R q w := by
  refine ⟨h.coreDistinct, hw, h.coreTriangles, ?_, ?_, ?_⟩
  · intro a ha b hb ab
    rcases h.corePairs a ha b hb ab with c | ⟨i, ia, ib⟩
    · exact Or.inl c
    · exact rows.paid i a b ab ia ib
  · intro x hx a ha b hb ab xa xb
    obtain ⟨i, hi, rep⟩ := cover x hx
    rcases rep.link a b ab xa xb (h.corePairs a ha b hb ab) with
      ⟨ia, ib⟩ | ⟨ia, na⟩ | ⟨ib, nb⟩
    · exact h.triangles i hi a ha b hb ab ia ib
    · exact na (h.spokes i hi a ha ia)
    · exact nb (h.spokes i hi b hb ib)
  · intro x hx a ha xa
    obtain ⟨i, hi, rep⟩ := cover x hx
    exact Classical.byContradiction fun n => by
      obtain ⟨ia, na⟩ := rep.bare a xa n
      exact na (h.spokes i hi a ha ia)

/-- Only large selections need extra distinct labels. -/
def Expands (e : T → T → Prop) (R : X → T → Prop) (U : I → T → Prop)
    (y j : Nat) : Prop :=
  ∀ l : List I, l.Nodup → y - j < l.length →
    ∃ w : List X, w.Nodup ∧ l.length + j ≤ w.length ∧
      ∀ x ∈ w, ∃ i ∈ l, Represents e R U i x

/-- More twins can be installed when the new support pattern lowers
the rank of the core. The pure bound here refers to the final graph. -/
theorem compressAt {s : Nat} (free : Free e R) (old : Cap e R y C)
    (rows : Rows e R U) (exp : Expands e R U (s+j) j)
    (pure : ∀ q l, Safe e U q l → q.length + s + j ≤ C) :
    Free e U ∧ Cap e U s (C - j) := by
  refine ⟨⟨free.1, rows.noTriangle⟩, ?_⟩
  intro q l h b hb twins
  by_cases big : s < l.length
  · obtain ⟨w, hw, len, cover⟩ := exp l h.contactsDistinct (by omega)
    have cap := old q w (returnLabels rows h hw cover) 0 (Nat.zero_le _) (by omega)
    have bz : b = 0 := by
      by_cases pos : 0 < b
      · rw [twins pos, List.length_nil] at big
        omega
      · omega
    omega
  · have cap := pure q l h
    by_cases pos : 0 < b
    · rw [twins pos, List.length_nil]
      omega
    · omega

theorem compress (free : Free e R) (old : Cap e R y C) (hj : j ≤ y)
    (rows : Rows e R U) (exp : Expands e R U y j) :
    Free e U ∧ Cap e U (y - j) (C - j) := by
  apply compressAt free old rows
  · rw [Nat.sub_add_cancel hj]
    exact exp
  · intro q l h
    have safe : Safe e R q [] := returnLabels rows h (by simp) (by simp)
    have cap := old q [] safe y (Nat.le_refl _) (fun _ => rfl)
    rw [List.length_nil] at cap
    omega

private theorem mapDistinct {f : I → X} (inj : ∀ a b, f a = f b → a = b)
    {l : List I} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih hl⟩
    intro m
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp m
    exact hi (inj a i eq ▸ ha)

private theorem firstBy (f : I → Nat) (l : List I) (pos : 0 < l.length) :
    ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b := by
  have hne : l.map f ≠ [] := List.length_pos_iff.mp (by simpa using pos)
  cases h : (l.map f).min? with
  | none => exact False.elim (hne (List.min?_eq_none_iff.mp h))
  | some n =>
    obtain ⟨hn, le⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    exact ⟨a, ha, fun b hb => le (f b) (List.mem_map_of_mem hb)⟩

/-- Orient a forest from the roots. Distinct children and strictly increasing
depth give at least one more distinct endpoint than selected edges. -/
theorem forest (parent child : I → X) (depth : X → Nat)
    (inj : ∀ a b, child a = child b → a = b)
    (lt : ∀ i, depth (parent i) < depth (child i))
    (left : ∀ i, Represents e R U i (parent i))
    (right : ∀ i, Represents e R U i (child i)) :
    Expands e R U y 1 := by
  intro l hl big
  obtain ⟨a, ha, least⟩ := firstBy (fun i => depth (child i)) l (by omega)
  refine ⟨parent a :: l.map child, List.nodup_cons.mpr ⟨?_, mapDistinct inj hl⟩,
    by simp, ?_⟩
  · intro m
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp m
    have h : depth (child a) ≤ depth (child b) := least b hb
    rw [eq] at h
    exact Nat.not_le_of_gt (lt a) h
  · intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact ⟨a, ha, left a⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact ⟨b, hb, right b⟩

theorem forestCap (free : Free e R) (old : Cap e R y C) (hy : 1 ≤ y)
    (rows : Rows e R U) (parent child : I → X) (depth : X → Nat)
    (inj : ∀ a b, child a = child b → a = b)
    (lt : ∀ i, depth (parent i) < depth (child i))
    (left : ∀ i, Represents e R U i (parent i))
    (right : ∀ i, Represents e R U i (child i)) :
    Free e U ∧ Cap e U (y - 1) (C - 1) :=
  compress free old hy rows (forest parent child depth inj lt left right)

/-- A whole row included with its old bare spokes still bare. -/
theorem whole {i : I} {x : X} (inc : ∀ a, R x a → U i a)
    (iso : ∀ a, R x a → ¬ Spoke e (R x) a → ¬ Spoke e (U i) a) :
    Represents e R U i x where
  bare a ha n := ⟨inc a ha, iso a ha n⟩
  link a b _ ha hb _ := Or.inl ⟨inc a ha, inc b hb⟩

/-- Keep only the old spokes retained by a chosen representative row. -/
def project (R : X → T → Prop) (U : I → T → Prop) (f : X → I) (x : X) (a : T) :=
  R x a ∧ U (f x) a

theorem projected (f : X → I) (h : ∀ x, Represents e R U (f x) x) (x : X) :
    Represents e R (project R U f) x x := by
  have lift : ∀ a, Spoke e (project R U f x) a → Spoke e (U (f x)) a := by
    rintro a ⟨b, ab, hb⟩
    exact ⟨b, ab, hb.2⟩
  constructor
  · intro a ha n
    obtain ⟨ia, na⟩ := (h x).bare a ha n
    exact ⟨⟨ha, ia⟩, fun k => na (lift a k)⟩
  · intro a b ab ha hb s
    have su : Support e U a b := by
      rcases s with t | ⟨z, za, zb⟩
      · exact Or.inl t
      · exact Or.inr ⟨f z, za.2, zb.2⟩
    rcases (h x).link a b ab ha hb su with ⟨ia, ib⟩ | ⟨ia, na⟩ | ⟨ib, nb⟩
    · exact Or.inl ⟨⟨ha, ia⟩, ⟨hb, ib⟩⟩
    · exact Or.inr (Or.inl ⟨⟨ha, ia⟩, fun k => na (lift a k)⟩)
    · exact Or.inr (Or.inr ⟨⟨hb, ib⟩, fun k => nb (lift b k)⟩)

/-- When every old contact is represented, projecting the representatives
back onto the old spokes preserves the cap on the original order. -/
theorem projectCap (free : Free e R) (old : Cap e R y C)
    (f : X → I) (h : ∀ x, Represents e R U (f x) x) :
    Free e (project R U f) ∧ Cap e (project R U f) y C := by
  have rows : Rows e R (project R U f) := by
    constructor
    · intro x a b c tri ha hb hc
      exact free.2 x a b c tri ha.1 hb.1 hc.1
    · intro x a b _ ha hb
      exact Or.inr ⟨x, ha.1, hb.1⟩
  apply compress free old (Nat.zero_le y) rows
  intro l hl _
  exact ⟨l, hl, Nat.le_refl _, fun x hx => ⟨x, hx, projected f h x⟩⟩

/-- Bookkeeping after smaller-cap comparison. Here t is the original
core size and z the number discarded from it. -/
theorem loss {t x m z big small : Nat}
    (failure : t + x + y = big + 1) (hj : j ≤ y) (mono : small ≤ big)
    (bound : t - z + m + (y - j) ≤ small) :
    big - small + 1 ≤ x + z + j - m := by
  omega

end Twins87

#print axioms Twins87.returnLabels
#print axioms Twins87.compressAt
#print axioms Twins87.compress
#print axioms Twins87.forest
#print axioms Twins87.forestCap
#print axioms Twins87.whole
#print axioms Twins87.projected
#print axioms Twins87.projectCap
#print axioms Twins87.loss
