import Basic110

/-! Re-expose the two 23 edges of the joined graph, keeping every
old exterior label and every matching vertex. -/
namespace Prepared110
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four Erdos151.RamseyRelative.Gap
open Forest86

inductive Spare where
  | a0 | b0 | e0 | f0 | a1 | b1 | e1 | f1
  deriving DecidableEq
open Spare

def spares : Enumeration Spare :=
  ⟨[a0,b0,e0,f0,a1,b1,e1,f1], by decide, by intro s; cases s <;> decide⟩

def keep : Spare → SiteV
  | a0 => .inl .a
  | b0 => .inl .b
  | e0 => .inl .e
  | f0 => .inl .f
  | a1 => .inr .a
  | b1 => .inr .b
  | e1 => .inr .e
  | f1 => .inr .f

def exposeSite : EndV → SiteV
  | .inl false => .inl .c
  | .inl true => .inl .d
  | .inr false => .inr .c
  | .inr true => .inr .d

def spareZone : Spare → Zone
  | a0 => .t0
  | b0 => .t1
  | e0 => .s
  | f0 => .r
  | a1 => .l
  | b1 => .d
  | e1 | f1 => .other

def relabel {α : Type} : Sum (Sum α Spare) EndV → Sum α SiteV
  | .inl (.inl v) => .inl v
  | .inl (.inr s) => .inr (keep s)
  | .inr i => .inr (exposeSite i)

def unpack {α : Type} : Sum α SiteV → Sum (Sum α Spare) EndV
  | .inl v => .inl (.inl v)
  | .inr (.inl .a) => .inl (.inr a0)
  | .inr (.inl .b) => .inl (.inr b0)
  | .inr (.inl .c) => .inr (.inl false)
  | .inr (.inl .d) => .inr (.inl true)
  | .inr (.inl .e) => .inl (.inr e0)
  | .inr (.inl .f) => .inl (.inr f0)
  | .inr (.inr .a) => .inl (.inr a1)
  | .inr (.inr .b) => .inl (.inr b1)
  | .inr (.inr .c) => .inr (.inr false)
  | .inr (.inr .d) => .inr (.inr true)
  | .inr (.inr .e) => .inl (.inr e1)
  | .inr (.inr .f) => .inl (.inr f1)

theorem relabel_inverse {α : Type} :
    (∀ x, unpack (relabel (α := α) x) = x) ∧ (∀ y, relabel (unpack (α := α) y) = y) := by
  constructor
  · rintro ((x|s)|((_|_)|(_|_)))
    · rfl
    · cases s <;> rfl
    all_goals rfl
  · rintro (x|(s|s))
    · rfl
    all_goals cases s <;> rfl

private theorem exposed_edges (i j : EndV) :
    siteEdge (exposeSite i) (exposeSite j) ↔ endEdge i j := by
  rcases i with ((_|_)|(_|_)) <;> rcases j with ((_|_)|(_|_)) <;>
    simp [siteEdge, graph, exposeSite, endEdge, across, pair, link, edge]

private theorem exposed_spares (i : EndV) (s : Spare) :
    siteEdge (exposeSite i) (keep s) ↔ endRows spareZone i s := by
  rcases i with ((_|_)|(_|_)) <;> cases s <;>
    simp [siteEdge, graph, exposeSite, keep, endRows, endRow, across, link, edge] <;> decide

variable {p q u v : Nat} (A : Frame p u) (B : Frame q v) (le : p ≤ q)

open Classical in
/-- Left labels only contribute to R', S', L' and D', respectively.
The two redirect predicates are X_S and X_R on the same matching. -/
noncomputable def leftZone (a : A.V) : Zone :=
  if endRow A.z false false a then .r else
  if endRow A.z false true a then .s else
  if shift A B le (S true) a then .l else
  if shift A B le (R true) a then .d else .other

private theorem left_spec (a : A.V) :
    (endRow A.z false false a ↔ R false (leftZone A B le a) = true) ∧
    (endRow A.z false true a ↔ S false (leftZone A B le a) = true) ∧
    (∀ i, shift A B le (S true) a ↔ L i (leftZone A B le a) = true) ∧
    (∀ i, shift A B le (R true) a ↔ D i (leftZone A B le a) = true) := by
  have sep := (triangle_iff.mp A.good.2.1).2.2.2 (.inl false) (.inl true)
    (show false ≠ true by decide)
  have clear (b : Bool) (h : endRow A.z false b a) (t : Zone → Bool) :
      ¬ shift A B le t a := by
    rintro ⟨j, rfl, _⟩
    exact A.free j false b h
  have rd : shift A B le (S true) a → ¬ shift A B le (R true) a := by
    rintro ⟨j, rfl, hs⟩ ⟨k, eq, hr⟩
    obtain rfl := A.inj eq
    have dis (z : Zone) : S true z = true → R true z = true → False := by
      cases z <;> decide
    exact dis _ hs hr
  by_cases ha : endRow A.z false false a
  · have hb : ¬ endRow A.z false true a := sep a ha
    simp [leftZone, ha, hb, clear false ha] <;> decide
  by_cases hb : endRow A.z false true a
  · simp [leftZone, ha, hb, clear true hb] <;> decide
  by_cases hs : shift A B le (S true) a
  · simp [leftZone, ha, hb, hs, rd hs] <;> decide
  by_cases hr : shift A B le (R true) a <;> simp [leftZone, ha, hb, hs, hr] <;> decide

abbrev Exterior := Sum (BaseV A B) Spare

noncomputable def primeZone : Exterior A B → Zone :=
  Sum.elim (Sum.elim (Sum.elim (leftZone A B le) B.z) (fun _ => .other)) spareZone

def primeEdge (x y : Exterior A B) : Prop :=
  joined A B le (relabel (.inl x)) (relabel (.inl y))

theorem prime_end (i : EndV) (x : Exterior A B) :
    joined A B le (.inr (exposeSite i)) (relabel (.inl x)) ↔
      endRows (primeZone A B le) i x := by
  rcases x with (((a|b)|j)|s)
  · obtain ⟨_, _, hl, hd⟩ := left_spec A B le a
    rcases i with ((_|_)|(_|_))
    · exact hl false
    · exact hd false
    · exact hl true
    · exact hd true
  · rcases i with ((_|_)|(_|_)) <;> exact Iff.rfl
  · rcases i with ((_|_)|(_|_)) <;> change False ↔ false = true <;> decide
  · cases i with
    | inl b => exact exposed_spares (.inl b) s
    | inr b => exact exposed_spares (.inr b) s

theorem prime_r (x : Exterior A B) :
    primeEdge A B le (.inr a0) x ↔ x = .inr b0 ∨ R false (primeZone A B le x) = true := by
  rcases x with (w|s)
  · rw [show (Sum.inl w : Exterior A B) = .inr b0 ↔ False by simp, false_or]
    rcases w with ((a|b)|j)
    · exact (left_spec A B le a).1
    · exact Iff.rfl
    · change False ↔ false = true
      decide
  · change siteEdge (keep a0) (keep s) ↔ _ ∨ R false (spareZone s) = true
    cases s <;> simp [siteEdge, keep, graph, across, link, edge] <;> decide

theorem prime_s (x : Exterior A B) :
    primeEdge A B le (.inr b0) x ↔ x = .inr a0 ∨ S false (primeZone A B le x) = true := by
  rcases x with (w|s)
  · rw [show (Sum.inl w : Exterior A B) = .inr a0 ↔ False by simp, false_or]
    rcases w with ((a|b)|j)
    · exact (left_spec A B le a).2.1
    · exact Iff.rfl
    · change False ↔ false = true
      decide
  · change siteEdge (keep b0) (keep s) ↔ _ ∨ S false (spareZone s) = true
    cases s <;> simp [siteEdge, keep, graph, across, link, edge] <;> decide

/-- The complete edge relation in normal form, including both orientations
of every contact. -/
theorem prime_adj (h : Host (joined A B le)) (x y : Sum (Exterior A B) EndV) :
    graph (primeEdge A B le) endEdge (endRows (primeZone A B le)) x y ↔
      joined A B le (relabel x) (relabel y) := by
  rcases x with a|i <;> rcases y with b|j
  · exact Iff.rfl
  · exact (prime_end A B le j a).symm.trans ⟨h.symm _ _, h.symm _ _⟩
  · exact (prime_end A B le i b).symm
  · exact (exposed_edges i j).symm

end Prepared110
