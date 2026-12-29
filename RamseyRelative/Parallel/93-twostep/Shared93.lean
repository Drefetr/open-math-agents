import Audit69

/-! Two ranks from independent labels with few common contacts.
The site enumeration is W = 0..3 followed by four triples. -/
namespace Erdos151.RamseyRelative.Gap.Shared93
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Components (BothRows)

def neighbours93 : Nat → List Nat
  | 0 => [1, 4, 8, 9, 11, 14]
  | 1 => [0, 5, 6, 7, 12, 15]
  | 2 => [3, 5, 8, 10, 14, 15]
  | 3 => [2, 6, 9, 11, 12, 13]
  | 4 => [0, 7, 12, 15]
  | 5 => [1, 2, 9, 11, 13]
  | 6 => [1, 3, 8, 10, 14]
  | 7 => [1, 4, 11, 14]
  | 8 => [0, 2, 6, 12, 13]
  | 9 => [0, 3, 5, 10, 15]
  | 10 => [2, 6, 9, 13]
  | 11 => [0, 3, 5, 7, 15]
  | 12 => [1, 3, 4, 8, 14]
  | 13 => [3, 5, 8, 10]
  | 14 => [0, 2, 6, 7, 12]
  | 15 => [1, 2, 4, 9, 11]
  | _ => []

def edge (i j : Fin 16) := (neighbours93 i.val).contains j.val
abbrev link (i j : Fin 16) := edge i j = true
def group (i : Fin 16) : Fin 4 := ⟨(i.val - 4) / 3, by omega⟩
def keep (P : Fin 4 → Prop) (i : Fin 16) : Prop := i.val < 4 ∨ P (group i)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private theorem shape : Host link ∧ TriangleFreeOn link allV ∧
    ∀ i j, link i j → 4 ≤ i.val → 4 ≤ j.val → group i ≠ group j := by
  have tri : ∀ i j k : Fin 16, link i j → link j k → ¬ link k i := by decide +kernel
  exact ⟨⟨by decide +kernel, by decide +kernel⟩,
    fun i j k _ _ _ => tri i j k, by decide +kernel⟩

private def mask (a b c d : Bool) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def allow (m : Fin 4 → Bool) (i : Fin 16) : Bool :=
  decide (i.val < 4) || m (group i)

private def tests (m : Fin 4 → Bool) : Prop :=
  let l := (List.finRange 16).filter (allow m)
  let k := ((List.finRange 4).filter m).length
  l.length = 4 + 3*k ∧ siteTest edge 16 (2+k) l = true

private instance (m : Fin 4 → Bool) : Decidable (tests m) := by
  unfold tests
  infer_instance

private theorem profiles (m : Fin 4 → Bool) : tests m := by
  have h : ∀ a b c d : Bool, tests (mask a b c d) := by decide +kernel
  have same : m = mask (m 0) (m 1) (m 2) (m 3) := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [same]
  exact h _ _ _ _

private theorem count {n : Nat} (P : Fin n → Prop) (m : Fin n → Bool)
    (hm : ∀ i, m i = true ↔ P i) :
    (indices n).card P = ((List.finRange n).filter m).length := by
  change weight P (List.finRange n) = _
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    by_cases h : P i
    · simp [h, ih, (hm i).mpr h, Nat.add_comm]
    · have e : m i = false := Bool.eq_false_iff.mpr (fun t => h ((hm i).mp t))
      simp [h, ih, e]

private theorem keptWeight {n : Nat} (S : Fin n → Prop) (m : Fin n → Bool)
    (hm : ∀ i, S i → m i = true) (l : List (Fin n)) :
    weight S (l.filter m) = weight S l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : m i with
    | false =>
      have off : ¬ S i := fun si => Bool.false_ne_true (h.symm.trans (hm i si))
      simp [h, off, ih]
    | true => simp [h, ih]

/-- The number of sites and the cap on each union of classes with W. -/
theorem profile (P : Fin 4 → Prop) :
    (indices 16).card (keep P) = 4 + 3 * (indices 4).card P ∧
    Capped link (indices 16).card (2 + (indices 4).card P) (keep P) := by
  classical
  let m := fun i => decide (P i)
  have hm (i) : m i = true ↔ P i := decide_eq_true_iff
  have ha (i) : allow m i = true ↔ keep P i := by simp [allow, keep, hm]
  rw [count P m hm, count _ _ ha]
  refine ⟨(profiles m).1, ?_⟩
  intro S sub ind
  have le := siteTest_sound (D := edge) ind 16 _ _ (profiles m).2
  rw [keptWeight S (allow m) (fun i h => (ha i).mpr (sub i h))] at le
  exact le

variable {α : Type} {d : Enumeration α} {Q : α → α → Prop} {q : Nat}
    {v : Fin 4 → α} {P : Fin 4 → Prop} {T : α → Prop}

/-- The allowed groups index independent old labels outside T. Their rows
on T have to be disjoint only there. The other indices are unused. -/
structure Exposure (Q : α → α → Prop) (v : Fin 4 → α) (P : Fin 4 → Prop)
    (T : α → Prop) : Prop where
  inj : Function.Injective v
  outside : ∀ i, P i → ¬ T (v i)
  ind : ∀ i j, P i → P j → ¬ Q (v i) (v j)
  unique : ∀ i j, P i → P j → ∀ x, T x → Q (v i) x → Q (v j) x → i = j

def row (Q : α → α → Prop) (v : Fin 4 → α) (P : Fin 4 → Prop)
    (T : α → Prop) (i : Fin 16) (x : α) :=
  4 ≤ i.val ∧ P (group i) ∧ T x ∧ Q (v (group i)) x

private theorem refill (h : Good d q Q) (e : Exposure Q v P T)
    {I : α → Prop} (inside : Inside I T) (ii : Independent Q I)
    {A : Fin 4 → Prop} (sub : Inside A P) (free : ∀ i, A i → ∀ x, I x → ¬ Q (v i) x) :
    d.card I + (indices 4).card A ≤ q := by
  have dis : Apart I (image v A) := by
    rintro _ ix ⟨i, ai, rfl⟩
    exact e.outside i (sub i ai) (inside _ ix)
  rw [← card_image d (indices 4) e.inj A, ← card_union d dis]
  apply h.2.2 _ (fun _ _ => trivial)
  rintro x y (ix|⟨i, ai, rfl⟩) (iy|⟨j, aj, rfl⟩)
  · exact ii _ _ ix iy
  · exact fun xy => free j aj _ ix (h.1.symm _ _ xy)
  · exact free i ai _ iy
  · exact e.ind i j (sub i ai) (sub j aj)

/-- The construction works at any cap and does not assume extremality. -/
theorem replace (h : Good d q Q) (e : Exposure Q v P T) :
    Realized (q+2) (d.card T + (4 + 3 * (indices 4).card P)) := by
  let R := row Q v P T
  have tf : TriangleFreeOn (graph Q link R) allV := by
    refine triangle_iff.mpr ⟨h.2.1, shape.2.1, ?_, ?_⟩
    · intro i x y rx ry xy
      exact h.2.1 _ x y trivial trivial trivial rx.2.2.2 xy (h.1.symm _ _ ry.2.2.2)
    · intro i j ij x rx ry
      exact shape.2.2 i j ij rx.1 ry.1
        (e.unique _ _ rx.2.1 ry.2.1 x rx.2.2.1 rx.2.2.2 ry.2.2.2)
  let L : Sum α (Fin 16) → Prop := Sum.elim T (keep P)
  have size : (d.sum (indices 16)).card L = d.card T + (4 + 3 * (indices 4).card P) := by
    rw [Enumeration.card_sum]
    exact congrArg (d.card T + ·) (profile P).1
  rw [← size]
  apply realized_subset (graph_host h.1 shape.1) tf
  intro U sub ind
  let I := fun x => U (.inl x)
  let S := fun i => U (.inr i)
  obtain ⟨si, ii, away⟩ := (independent_iff _).mp ind
  have it (x) (ix : I x) : T x := sub (.inl x) ix
  let A := fun j => P j ∧ ∀ x, I x → ¬ Q (v j) x
  have old := refill h e it ii (A := A) (fun _ a => a.1) (fun _ a => a.2)
  have covers : Inside S (keep A) := by
    intro i su
    rcases (show keep P i from sub (.inr i) su) with lt|pg
    · exact .inl lt
    by_cases lt : i.val < 4
    · exact .inl lt
    exact .inr ⟨pg, fun x ix adj => away i su x ix ⟨by omega, pg, it x ix, adj⟩⟩
  have new := (profile A).2 S covers si
  rw [Enumeration.card_sum]
  change d.card I + (indices 16).card S ≤ q + 2
  omega

/-- The order premise allows deletion of the three labels and one extra
point, or four labels and three extra points, for a nine-point gain. -/
theorem nine (h : Good d q Q) (e : Exposure Q v P T) (ext : d.card allV = M q)
    (cost : d.card allV + 5 ≤ d.card T + 3 * (indices 4).card P) :
    M q + 9 ≤ M (q+2) := by
  have bound := realized_iff.mp (replace h e)
  omega

/-- A four-point hit one rank up can be checked on its actual complement.
An exposure there supplies the last point without a gap hypothesis. -/
theorem hit_gain {C : Nat} {D : α → Prop} (hc : 8 ≤ C)
    (h : Good d (C-1) Q) (ext : d.card allV = M (C-1))
    (size : d.card D = 4) (hit : Hits Q d.card (C-1) allV D)
    {u : Fin 4 → Subtype (fun x => ¬ D x)}
    {F : Subtype (fun x => ¬ D x) → Prop}
    (e : Exposure (fun x y => Q x.val y.val) u P F)
    (cost : M (C-2) + 5 ≤ (select d (fun x => ¬ D x)).card F + 3 * (indices 4).card P) :
    M (C-2) + 9 ≤ M C := by
  have one := iterated_gap (q := C-2) (by omega) 1
  have two := iterated_gap (q := C-1) (by omega) 1
  rw [show C-2+1 = C-1 by omega] at one
  rw [show C-1+1 = C by omega] at two
  by_cases eq : M C = M (C-1) + 4
  · obtain ⟨cap, countT, _⟩ := preceding_hit hc eq h ext size hit
    have good := induced_good h.1 h.2.1 cap (select d (fun x => ¬ D x))
      (K := fun x y => Q x.val y.val) (f := Subtype.val)
      (fun _ _ => Subtype.ext) (fun x => x.property) (fun _ _ => Iff.rfl)
    have full := (select_card d (fun x => ¬ D x)).trans countT
    have result := nine good e full (by omega)
    rwa [show C-2+2 = C by omega] at result
  · omega

#check profile
#print axioms profile
#check replace
#print axioms replace
#check nine
#print axioms nine
#check hit_gain
#print axioms hit_gain
end Erdos151.RamseyRelative.Gap.Shared93
