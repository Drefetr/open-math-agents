import Block

/-! The fifteen sites of 54 §1. The branching test generalizes 59/CapCheck
to a Boolean adjacency table and starts on the whole induced list. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (weight weight_nil weight_cons)

variable {n : Nat} {D : Fin n → Fin n → Bool}

def siteClear (D : Fin n → Fin n → Bool) (x : Fin n) (xs : List (Fin n)) :=
  xs.filter fun y => !(D x y)

/-- A successful computation bounds selections from the list. Exhausting
the fuel while the list is nonempty returns false. -/
def siteTest (D : Fin n → Fin n → Bool) : Nat → Nat → List (Fin n) → Bool
  | _, _, [] => true
  | 0, _, _::_ => false
  | _+1, 0, _::_ => false
  | r+1, q+1, x::xs => if xs.length ≤ q then true else
      siteTest D r (q+1) xs && siteTest D r q (siteClear D x xs)

private theorem site_length (I : Fin n → Prop) (l : List (Fin n)) :
    weight I l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [weight_cons, List.length_cons]
    split <;> omega

private theorem site_filter_weight {I : Fin n → Prop} (keep : Fin n → Bool)
    (ok : ∀ i, I i → keep i = true) (xs : List (Fin n)) :
    weight I (xs.filter keep) = weight I xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases hit : keep y with
    | false =>
      have no : ¬ I y := fun iy => Bool.false_ne_true (hit.symm.trans (ok y iy))
      simp [hit, no, ih]
    | true => simp [hit, ih]

private theorem site_clear_weight {I : Fin n → Prop}
    (ind : Independent (fun i j => D i j = true) I)
    {x : Fin n} (ix : I x) (xs : List (Fin n)) :
    weight I (siteClear D x xs) = weight I xs := by
  unfold siteClear
  apply site_filter_weight
  intro y iy
  change (!(D x y)) = true
  cases hit : D x y with
  | false => rfl
  | true => exact (ind x y ix iy hit).elim

/-- No symmetry or other hypotheses on D. The predicate I need not be decidable. -/
theorem siteTest_sound {I : Fin n → Prop} (ind : Independent (fun i j => D i j = true) I)
    (r q : Nat) (xs : List (Fin n)) (ok : siteTest D r q xs = true) :
    weight I xs ≤ q := by
  induction r generalizing q xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons => simp [siteTest] at ok
  | succ r ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      cases q with
      | zero => simp [siteTest] at ok
      | succ q =>
        by_cases small : xs.length ≤ q
        · exact Nat.le_trans (site_length I (x::xs)) (Nat.succ_le_succ small)
        rw [siteTest, if_neg small, Bool.and_eq_true] at ok
        rw [weight_cons]
        by_cases ix : I x
        · have le := ih q _ ok.2
          rw [site_clear_weight ind ix] at le
          rw [if_pos ix]
          omega
        · rw [if_neg ix, Nat.zero_add]
          exact ih (q+1) _ ok.1

/-- Labels 0..6 form W, 7..10 are p₀..p₃, and 11..14 are q₀..q₃.
Each list gives the full neighbourhood, in increasing order. -/
def fifteenNeighbours : Nat → List Nat
  | 0 => [5, 6, 7, 8, 11]
  | 1 => [4, 7, 10, 11, 13]
  | 2 => [3, 5, 8, 11, 14]
  | 3 => [2, 6, 9, 12, 13]
  | 4 => [1, 8, 9, 12, 14]
  | 5 => [0, 2, 9, 10, 13]
  | 6 => [0, 3, 10, 14]
  | 7 => [0, 1, 12, 14]
  | 8 => [0, 2, 4, 13]
  | 9 => [3, 4, 5, 11]
  | 10 => [1, 5, 6, 12]
  | 11 => [0, 1, 2, 9]
  | 12 => [3, 4, 7, 10]
  | 13 => [1, 3, 5, 8]
  | 14 => [2, 4, 6, 7]
  | _ => []

def fifteenEdge (i j : Fin 15) : Bool := (fifteenNeighbours i.val).contains j.val

abbrev fifteenLink (i j : Fin 15) : Prop := fifteenEdge i j = true

inductive SiteClass where
  | p | q | r | s | solo
  deriving DecidableEq

def siteClass (i : Fin 15) : SiteClass :=
  if i.val < 3 then .r else if i.val < 6 then .s else if i.val = 6 then .solo
  else if i.val < 11 then .p else .q

def OmitsClass (S : Fin 15 → Prop) (a : SiteClass) : Prop :=
  ∀ i, S i → siteClass i ≠ a

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem fifteen_shape : Host fifteenLink ∧ TriangleFreeOn fifteenLink allV := by
  have tri : ∀ i j k : Fin 15, fifteenLink i j → fifteenLink j k → ¬ fifteenLink k i :=
    by decide +kernel
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, fun i j k _ _ _ => tri i j k⟩

set_option maxHeartbeats 2000000 in
/-- A single inequality certifies all four independent attachment classes
and the singleton with empty row. -/
theorem fifteen_classes : ∀ i j, fifteenLink i j → siteClass i ≠ siteClass j := by
  decide +kernel

private theorem masked_cap {S : Fin 15 → Prop} (s : Independent fifteenLink S)
    (A : Fin 15 → Prop) [DecidablePred A] (sub : Inside S A) (q : Nat)
    (ok : siteTest fifteenEdge 15 q ((List.finRange 15).filter fun i => decide (A i)) = true) :
    (indices 15).card S ≤ q := by
  have le := siteTest_sound (D := fifteenEdge) s 15 q _ ok
  have keep (i : Fin 15) (si : S i) : decide (A i) = true := decide_eq_true (sub i si)
  rw [site_filter_weight (fun i => decide (A i)) keep] at le
  exact le

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
/-- In order, W, L minus P, L minus Q, L minus both outer classes, and L. -/
theorem fifteen_caps (S : Fin 15 → Prop) (s : Independent fifteenLink S) :
    (OmitsClass S .p → OmitsClass S .q → (indices 15).card S ≤ 3) ∧
    (OmitsClass S .p → (indices 15).card S ≤ 4) ∧
    (OmitsClass S .q → (indices 15).card S ≤ 4) ∧
    (OmitsClass S .r → OmitsClass S .s → (indices 15).card S ≤ 4) ∧
    (indices 15).card S ≤ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    exact masked_cap s (fun i => siteClass i ≠ .p ∧ siteClass i ≠ .q)
      (fun i hi => ⟨p i hi, q i hi⟩) 3 (by decide +kernel)
  · intro p
    exact masked_cap s (fun i => siteClass i ≠ .p) p 4 (by decide +kernel)
  · intro q
    exact masked_cap s (fun i => siteClass i ≠ .q) q 4 (by decide +kernel)
  · intro r t
    exact masked_cap s (fun i => siteClass i ≠ .r ∧ siteClass i ≠ .s)
      (fun i hi => ⟨r i hi, t i hi⟩) 4 (by decide +kernel)
  · exact siteTest_sound (D := fifteenEdge) s 15 5 (List.finRange 15) (by decide +kernel)

end Erdos151.RamseyRelative.Gap
