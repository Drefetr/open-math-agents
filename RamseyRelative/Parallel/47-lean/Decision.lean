import Edits
import CheckGraph

/-! A second route to the decision. Generate candidates by toggling
    unordered pairs and choosing all cross incidences, then test the graph
    directly. Soundness rechecks even the cost of each proposed graph. -/
namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct

variable {α β : Type}

abbrev rel (A : α → β → Bool) := fun x y => A x y = true

def choices : List α → Nat → List (List α)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | x :: xs, n+1 => choices xs (n+1) ++ (choices xs n).map (List.cons x)

theorem choices_complete (xs : List α) (p : α → Bool) (n : Nat)
    (le : (xs.filter p).length ≤ n) : xs.filter p ∈ choices xs n := by
  induction xs generalizing n with
  | nil => simp [choices]
  | cons x xs ih =>
    cases n with
    | zero =>
      have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
      simp [choices, h]
    | succ n =>
      rw [choices]
      by_cases b : p x = true
      · rw [List.filter_cons_of_pos b, List.length_cons] at le
        rw [List.filter_cons_of_pos b]
        exact List.mem_append.mpr (.inr (List.mem_map_of_mem (ih n (Nat.le_of_succ_le_succ le))))
      · rw [List.filter_cons_of_neg b] at le ⊢
        exact List.mem_append.mpr (.inl (ih _ le))

def changes (d : Enumeration α) (H K : α → α → Bool) : List (α × α) :=
  (pairs d.labels).filter (fun p => H p.1 p.2 ^^ K p.1 p.2)

theorem changes_length (d : Enumeration α) (H K : α → α → Bool) :
    (changes d H K).length = distance d (rel H) (rel K) := by
  unfold changes distance pairCount
  induction pairs d.labels with
  | nil => rfl
  | cons p ps ih =>
    cases h : H p.1 p.2 <;> cases k : K p.1 p.2 <;> simp [rel, h, k, ih, Nat.add_comm]

variable [DecidableEq α]

def toggle (H : α → α → Bool) (es : List (α × α)) (x y : α) : Bool :=
  H x y ^^ decide ((x,y) ∈ es ∨ (y,x) ∈ es)

theorem toggle_changes (d : Enumeration α) {H K : α → α → Bool}
    (h : Host (rel H)) (k : Host (rel K)) : toggle H (changes d H K) = K := by
  have sym {A : α → α → Bool} (a : Host (rel A)) (x y : α) : A y x = A x y :=
    Bool.eq_iff_iff.mpr ⟨a.symm _ _, a.symm _ _⟩
  funext x y
  by_cases eq : x = y
  · subst y
    have a := Bool.eq_false_iff.mpr (h.irr x)
    have b := Bool.eq_false_iff.mpr (k.irr x)
    simp [toggle, changes, a, b]
  · simp only [toggle, changes, List.mem_filter, sym h x y, sym k x y]
    rcases pairs_cover d eq with xy | yx
    · cases a : H x y <;> cases b : K x y <;> simp [xy]
    · cases a : H x y <;> cases b : K x y <;> simp [yx]

def variants (d : Enumeration α) (H : α → α → Bool) (n : Nat) : List (α → α → Bool) :=
  (choices (pairs d.labels) n).map (toggle H)

theorem variants_complete (d : Enumeration α) {H : α → α → Bool}
    (h : Host (rel H)) {K : α → α → Prop} (k : Host K) {n : Nat}
    (le : distance d (rel H) K ≤ n) : ∃ A ∈ variants d H n, rel A = K := by
  classical
  let A := fun x y => decide (K x y)
  have eq : rel A = K := by funext x y; simp [rel, A]
  have ha : Host (rel A) := eq.symm ▸ k
  refine ⟨A, List.mem_map.mpr ⟨changes d H A, ?_, toggle_changes d h ha⟩, eq⟩
  apply choices_complete
  change (changes d H A).length ≤ n
  rwa [changes_length, eq]

def layouts : List (Port → Port → Bool) :=
  variants ports (fun _ _ => false) (pairs ports.labels).length

theorem layouts_complete {L : Port → Port → Prop} (l : Host L) :
    ∃ A ∈ layouts, rel A = L := by
  apply variants_complete ports (H := fun _ _ => false) ⟨fun _ _ e => e, fun _ e => nomatch e⟩ l
  have bound (xs : List (Port × Port)) (E : Port × Port → Prop) : weight E xs ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons p ps ih =>
      rw [weight_cons, List.length_cons]
      split <;> omega
  exact bound _ _

def joinBits (K : α → α → Bool) (L : Port → Port → Bool) (R : Port → α → Bool) :
    Sum α Port → Sum α Port → Bool
  | .inl x, .inl y => K x y
  | .inl x, .inr i => R i x
  | .inr i, .inl x => R i x
  | .inr i, .inr j => L i j

omit [DecidableEq α] in
theorem joinBits_rel (K : α → α → Bool) (L : Port → Port → Bool) (R : Port → α → Bool) :
    rel (joinBits K L R) = graph (rel K) (rel L) (rel R) := by
  funext x y
  cases x <;> cases y <;> rfl

def search (d : Enumeration α) (H : α → α → Bool) (C budget : Nat) : Bool :=
  (variants d H budget).any fun K =>
    decide ((changes d H K).length ≤ budget) &&
      (relations ports d).any fun R => layouts.any fun L =>
        checkGraph (d.sum ports) C (joinBits K L R)

theorem search_iff (d : Enumeration α) {H : α → α → Bool}
    (h : Host (rel H)) (C budget : Nat) :
    search d H C budget = true ↔ Gain d (rel H) C budget := by
  simp only [search, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    changes_length, checkGraph_iff]
  constructor
  · rintro ⟨K, _, le, R, _, L, _, ok⟩
    exact ⟨_, ok, le⟩
  · intro gain
    obtain ⟨K, le, R, pass⟩ := exists_edits_iff.mp gain
    obtain ⟨L, ok⟩ := exists_internal_iff.mpr pass
    obtain ⟨k, mk, ek⟩ := variants_complete d h pass.old.1 le
    obtain ⟨r, mr, er⟩ := relations_complete ports d R
    obtain ⟨l, ml, el⟩ := layouts_complete (graph_host_iff.mp ok.1).2
    refine ⟨k, mk, ?_, r, mr, l, ml, ?_⟩
    · rwa [ek]
    · change rel r = R at er
      change Good _ _ (rel (joinBits k l r))
      rwa [joinBits_rel, ek, er, el]

theorem search_false_iff (d : Enumeration α) {H : α → α → Bool}
    (h : Host (rel H)) (C budget : Nat) :
    search d H C budget = false ↔ ¬ Gain d (rel H) C budget := by
  exact Bool.eq_false_iff.trans (not_congr (search_iff d h C budget))

end Erdos151.RamseyRelative.Triple
