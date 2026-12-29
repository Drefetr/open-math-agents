import Four

/-! The eleven sites of the balanced merge. The right-hand bonus at site
4 is available independently of the bonus from a common outer row. -/
namespace Erdos151.RamseyRelative.Gap.Round107
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

inductive Site where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | sX
  deriving DecidableEq

inductive Label where
  | a | b | u | w | nil
  deriving DecidableEq

open Site

def sites : Enumeration Site where
  labels := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,sX]
  nodup := by decide
  covers := by intro i; cases i <;> decide

def left : Site → Label
  | s2 | s5 | s6 => .a
  | s0 | s7 | s9 => .b
  | s1 | s8 => .u
  | s3 | sX => .w
  | s4 => .nil

def right : Site → Label
  | s3 | s8 | s9 => .a
  | s5 | s7 | sX => .b
  | s2 => .u
  | s4 | s6 => .w
  | s0 | s1 => .nil

def edge : Site → Site → Bool
  | s0, s3 | s0, s5 | s0, s6 | s0, sX
  | s1, s3 | s1, s4 | s1, s6 | s1, s9 | s1, sX
  | s2, s3 | s2, s4 | s2, s9 | s2, sX
  | s3, s0 | s3, s1 | s3, s2 | s3, s7
  | s4, s1 | s4, s2 | s4, s5 | s4, s8
  | s5, s0 | s5, s4 | s5, s9
  | s6, s0 | s6, s1 | s6, s7
  | s7, s3 | s7, s6 | s7, s8
  | s8, s4 | s8, s7 | s8, sX
  | s9, s1 | s9, s2 | s9, s5
  | sX, s0 | sX, s1 | sX, s2 | sX, s8 => true
  | _, _ => false

abbrev link (i j : Site) : Prop := edge i j = true

theorem sites_size : sites.card allV = 11 := by
  simp [sites, Enumeration.card, allV]

theorem shape : Host link ∧ TriangleFreeOn link allV := by
  have sym : ∀ i ∈ sites.labels, ∀ j ∈ sites.labels, link i j → link j i := by decide +kernel
  have irr : ∀ i ∈ sites.labels, ¬ link i i := by decide +kernel
  have tf : ∀ i ∈ sites.labels, ∀ j ∈ sites.labels, link i j →
      ∀ k ∈ sites.labels, link j k → ¬ link k i := by decide +kernel
  exact ⟨⟨fun i j => sym i (sites.covers i) j (sites.covers j),
    fun i => irr i (sites.covers i)⟩, fun i j k _ _ _ ij =>
    tf i (sites.covers i) j (sites.covers j) ij k (sites.covers k)⟩

theorem diff (i j : Site) (ij : link i j) : left i ≠ left j ∧ right i ≠ right j := by
  have h : ∀ x ∈ sites.labels, ∀ y ∈ sites.labels, link x y →
      left x ≠ left y ∧ right x ≠ right y := by decide +kernel
  exact h i (sites.covers i) j (sites.covers j) ij

def seen (S : Site → Prop) (col : Site → Label) (l : Label) : Prop :=
  ∃ i, S i ∧ col i = l

open Classical in
noncomputable def score (S : Site → Prop) (col : Site → Label) (extra : Prop) : Nat :=
  if seen S col .a ∨ seen S col .b then
    if seen S col .a ∧ seen S col .b ∧ extra then 2 else 1
  else 0

def common (S : Site → Prop) : Prop :=
  (seen S left .u ∧ seen S right .u) ∨ (seen S left .w ∧ seen S right .w)

private def has (f : Site → Bool) (col : Site → Label) (l : Label) : Bool :=
  sites.labels.any fun i => f i && decide (col i = l)

private def grade (f : Site → Bool) (col : Site → Label) (extra : Bool) : Nat :=
  if has f col .a || has f col .b then
    if has f col .a && has f col .b && extra then 2 else 1
  else 0

private def check (f : Site → Bool) : Bool :=
  if sites.labels.all (fun i => !(f i && sites.labels.any (fun j => f j && edge i j))) then
    let n := (sites.labels.filter f).length
    let c := (has f left .u && has f right .u) || (has f left .w && has f right .w)
    let b := f s4 && has f right .w
    decide (n ≤ 1 + grade f left c + grade f right b) ||
      decide (n ≤ 1 + grade f left false + grade f right (c || b))
  else true

private def mask (a b c d e f g h i j k : Bool) : Site → Bool
  | s0 => a | s1 => b | s2 => c | s3 => d | s4 => e | s5 => f
  | s6 => g | s7 => h | s8 => i | s9 => j | sX => k

set_option maxHeartbeats 2000000 in
private theorem checked (f : Site → Bool) : check f = true := by
  have h : ∀ a b c d e f g h i j k : Bool, check (mask a b c d e f g h i j k) = true := by
    decide +kernel
  have eq : mask (f s0) (f s1) (f s2) (f s3) (f s4) (f s5)
      (f s6) (f s7) (f s8) (f s9) (f sX) = f := by
    funext i; cases i <;> rfl
  exact eq ▸ h (f s0) (f s1) (f s2) (f s3) (f s4) (f s5)
    (f s6) (f s7) (f s8) (f s9) (f sX)

private theorem has_iff (f : Site → Bool) (col : Site → Label) (l : Label) :
    has f col l = true ↔ seen (fun i => f i = true) col l := by
  simp [has, seen, sites.covers]

private theorem grade_eq (f : Site → Bool) (col : Site → Label) (extra : Bool) :
    grade f col extra = score (fun i => f i = true) col (extra = true) := by
  unfold grade score
  split
  · rename_i h
    simp only [Bool.or_eq_true, has_iff] at h
    rw [if_pos h]
    split
    · rename_i h'
      simp only [Bool.and_eq_true, has_iff, and_assoc] at h'
      rw [if_pos h']
    · rename_i h'
      simp only [Bool.and_eq_true, has_iff, and_assoc] at h'
      rw [if_neg h']
  · rename_i h
    simp only [Bool.or_eq_true, has_iff] at h
    rw [if_neg h]

private theorem card_eq (f : Site → Bool) (xs : List Site) :
    (xs.filter f).length = weight (fun i => f i = true) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h, ih, Nat.add_comm]

theorem table (S : Site → Prop) (s : Independent link S) :
    sites.card S ≤ 1 + score S left (common S) + score S right (S .s4 ∧ seen S right .w) ∨
    sites.card S ≤ 1 + score S left False +
      score S right (common S ∨ (S .s4 ∧ seen S right .w)) := by
  classical
  let f := fun i => decide (S i)
  have eq : (fun i => f i = true) = S := by funext i; simp [f]
  have ind : sites.labels.all (fun i => !(f i && sites.labels.any (fun j => f j && edge i j))) =
      true := by
    apply List.all_eq_true.mpr
    intro i _
    have hh : ¬ (f i && sites.labels.any (fun j => f j && edge i j)) = true := by
      simp only [Bool.and_eq_true, List.any_eq_true, f, decide_eq_true_eq]
      rintro ⟨hi, j, _, hj, e⟩
      exact s i j hi hj e
    rwa [Bool.not_eq_true', ← Bool.not_eq_true]
  have h := checked f
  unfold check at h
  rw [if_pos ind] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, grade_eq, has_iff, card_eq,
    eq, Bool.false_eq_true] at h
  have e4 : (f s4 = true) = S s4 := congrFun eq s4
  rw [e4] at h
  exact h

end Erdos151.RamseyRelative.Gap.Round107
