import PriceIndex

/-!
The lower bound is stated for the old graph of one terminal side.
An edit certificate may list a changed old pair in either orientation.
Only the cardinality of the covering list is charged.
-/

namespace Price58

structure Graph (U : Type) where
  adj : U → U → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loop : ∀ u, ¬ adj u u

namespace Graph

variable {U : Type}

def Free (K : Graph U) (s : Finset U) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ K.adj x y

def TriangleFree (K : Graph U) : Prop :=
  ∀ {x y z}, K.adj x y → K.adj x z → ¬ K.adj y z

def Cap (K : Graph U) (C : ℕ) : Prop :=
  ∀ s : Finset U, K.Free s → s.card ≤ C

/-- The actual final-rank test, including the empty site set. -/
structure Extension {I : Type} (K : Graph U) (C : ℕ)
    (L : Graph I) (row : I → Finset U) : Prop where
  old : K.TriangleFree
  sites : L.TriangleFree
  rows : ∀ i, K.Free (row i)
  apart : ∀ i j, L.adj i j → Disjoint (row i) (row j)
  rank : ∀ (s : Finset I) (t : Finset U), L.Free s → K.Free t →
    (∀ i ∈ s, Disjoint (row i) t) → s.card + t.card ≤ C

/-- Cover the changed unordered pairs without imposing a canonical order on U. -/
def Covers (H K : Graph U) (E : Finset (U × U)) : Prop :=
  ∀ x y, (x,y) ∉ E → (y,x) ∉ E → (H.adj x y ↔ K.adj x y)

def Affordable (H K : Graph U) (h : ℕ) : Prop :=
  ∃ E : Finset (U × U), E.card ≤ h ∧ H.Covers K E

def Candidate (K : Graph U) (C : ℕ) (R : Finset U) : Prop :=
  K.Free R ∧ ∀ t : Finset U, K.Free t → Disjoint R t → t.card < C

theorem Free.mono {H : Graph U} {s t : Finset U} (a : H.Free t) (b : s ⊆ t) :
    H.Free s := fun x hx y hy => a x (b hx) y (b hy)

theorem Free.union [DecidableEq U] {H : Graph U} {s t : Finset U}
    (a : H.Free s) (b : H.Free t) (c : ∀ x ∈ s, ∀ y ∈ t, ¬ H.adj x y) :
    H.Free (s ∪ t) := by
  intro x hx y hy e
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · exact a x hx y hy e
  · exact c x hx y hy e
  · exact c y hy x hx (H.symm e)
  · exact b x hx y hy e

variable {K : Graph U} {C : ℕ} {I : Type} {L : Graph I} {R : I → Finset U}

theorem Extension.cap (ext : K.Extension C L R) : K.Cap C := by
  intro s hs
  simpa using ext.rank ∅ s (by simp [Free]) hs (by simp)

theorem Extension.candidate (ext : K.Extension C L R) (i : I) :
    K.Candidate C (R i) := by
  refine ⟨ext.rows i, ?_⟩
  intro s hs hdis
  have h := ext.rank {i} s (by simp [Free, L.loop]) hs (by simpa)
  simp only [Finset.card_singleton] at h
  omega

theorem Extension.forced [DecidableEq I] (ext : K.Extension C L R) {i j : I}
    (ne : i ≠ j) {s : Finset U} (hs : K.Free s) (size : C ≤ s.card + 1)
    (a : Disjoint (R i) s) (b : Disjoint (R j) s) : L.adj i j := by
  by_contra hyp
  have pair : L.Free {i,j} := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact L.loop _
    · exact hyp
    · exact fun e => hyp (L.symm e)
    · exact L.loop _
  have h := ext.rank {i,j} s pair hs (by simp [a,b])
  rw [Finset.card_pair ne] at h
  omega

end Graph

end Price58
