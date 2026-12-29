import Internal
import Erasure

/-! Count unordered changes to the whole old side. No sequence of
    intermediate graphs or intermediate cap hypotheses is involved. -/
namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct

variable {α : Type}

def pairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (Prod.mk x) ++ pairs xs

private theorem endpoints {xs : List α} {x y : α} (h : (x, y) ∈ pairs xs) :
    x ∈ xs ∧ y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    rcases List.mem_append.mp h with a | b
    · obtain ⟨w, hw, e⟩ := List.mem_map.mp a
      cases e
      exact ⟨.head _, List.mem_cons_of_mem _ hw⟩
    · exact ⟨List.mem_cons_of_mem _ (ih b).1, List.mem_cons_of_mem _ (ih b).2⟩

theorem pairs_nodup {xs : List α} (h : xs.Nodup) : (pairs xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    refine List.nodup_append.mpr ⟨List.Pairwise.map (Prod.mk z)
      (fun _ _ ne eq => ne (congrArg Prod.snd eq)) nd, ih nd, ?_⟩
    intro p hp q hq eq
    subst q
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
    exact fresh (endpoints hq).1

theorem pairs_asymm {xs : List α} (h : xs.Nodup) (x y : α) :
    (x, y) ∈ pairs xs → (y, x) ∉ pairs xs := by
  induction xs with
  | nil => simp [pairs]
  | cons z zs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    intro xy yx
    rcases List.mem_append.mp xy with a | a <;>
      rcases List.mem_append.mp yx with b | b
    · obtain ⟨w, hw, eq⟩ := List.mem_map.mp a
      cases eq
      obtain ⟨u, _, eq⟩ := List.mem_map.mp b
      cases eq
      exact fresh hw
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp a
      cases eq
      exact fresh (endpoints b).2
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp b
      cases eq
      exact fresh (endpoints a).2
    · exact ih nd a b

theorem pairs_cover (d : Enumeration α) {x y : α} (ne : x ≠ y) :
    (x, y) ∈ pairs d.labels ∨ (y, x) ∈ pairs d.labels := by
  suffices ∀ xs : List α, x ∈ xs → y ∈ xs →
      (x, y) ∈ pairs xs ∨ (y, x) ∈ pairs xs from this _ (d.covers x) (d.covers y)
  intro xs
  induction xs with
  | nil => simp
  | cons z zs ih =>
    intro hx hy
    rcases List.mem_cons.mp hx with rfl | tx
    · have m := (List.mem_cons.mp hy).resolve_left ne.symm
      exact .inl (List.mem_append.mpr (.inl (List.mem_map_of_mem m)))
    rcases List.mem_cons.mp hy with rfl | ty
    · exact .inr (List.mem_append.mpr (.inl (List.mem_map_of_mem tx)))
    exact (ih tx ty).imp (fun h => List.mem_append.mpr (.inr h))
      (fun h => List.mem_append.mpr (.inr h))

noncomputable def pairCount (d : Enumeration α) (E : α → α → Prop) : Nat :=
  weight (fun p => E p.1 p.2) (pairs d.labels)

noncomputable def distance (d : Enumeration α) (H K : α → α → Prop) : Nat :=
  pairCount d (fun x y => ¬ (H x y ↔ K x y))

variable {d : Enumeration α} {H K : α → α → Prop} {C budget : Nat}

theorem distance_zero_iff (h : Host H) (k : Host K) : distance d H K = 0 ↔ H = K := by
  have z (E : α × α → Prop) (xs : List (α × α)) :
      weight E xs = 0 ↔ ∀ p ∈ xs, ¬ E p := by
    induction xs with
    | nil => simp
    | cons p ps ih => by_cases e : E p <;> simp [e, ih]
  unfold distance pairCount
  rw [z]
  constructor
  · intro off
    funext x y
    apply propext
    by_cases eq : x = y
    · subst y
      exact iff_of_false (h.irr _) (k.irr _)
    rcases pairs_cover d eq with xy | yx
    · exact Classical.byContradiction (off _ xy)
    · have e : H y x ↔ K y x := Classical.byContradiction (off _ yx)
      exact ⟨fun a => k.symm _ _ (e.mp (h.symm _ _ a)),
        fun a => h.symm _ _ (e.mpr (k.symm _ _ a))⟩
  · rintro rfl p _ bad
    exact bad Iff.rfl

def oldPart (A : Sum α Port → Sum α Port → Prop) (x y : α) : Prop :=
  A (.inl x) (.inl y)

/-- Start with an arbitrary output relation on all N+3 labels. -/
def Gain (d : Enumeration α) (H : α → α → Prop) (C budget : Nat) : Prop :=
  ∃ A, Good (d.sum ports) C A ∧ distance d H (oldPart A) ≤ budget

theorem exists_edits_iff :
    Gain d H C budget ↔ ∃ K, distance d H K ≤ budget ∧ ∃ R, Test d K C R := by
  constructor
  · rintro ⟨A, ok, cost⟩
    refine ⟨oldPart A, cost, fun i x => A (.inr i) (.inl x),
      exists_internal_iff.mp ⟨fun i j => A (.inr i) (.inr j), ?_⟩⟩
    unfold oldPart
    rwa [decompose ok.1]
  · rintro ⟨K, cost, R, pass⟩
    obtain ⟨L, ok⟩ := exists_internal_iff.mpr pass
    exact ⟨graph K L R, ok, cost⟩

theorem exists_two_edits_iff :
    Gain d H C 2 ↔ ∃ K, distance d H K ≤ 2 ∧ ∃ R, Test d K C R :=
  exists_edits_iff

theorem no_two_edits_iff :
    ¬ Gain d H C 2 ↔ ∀ K, distance d H K ≤ 2 → ∀ R, ¬ Test d K C R := by
  rw [exists_two_edits_iff]
  exact ⟨fun h K b R t => h ⟨K,b,R,t⟩, fun h ⟨K,b,R,t⟩ => h K b R t⟩

theorem neither_side_iff (sides : Bool → α → α → Prop) :
    (¬ ∃ sign, Gain d (sides sign) C 2) ↔
      ∀ sign K, distance d (sides sign) K ≤ 2 → ∀ R, ¬ Test d K C R := by
  rw [not_exists]
  exact forall_congr' fun _ => no_two_edits_iff

theorem one_row_budget_iff {B : α → α → Prop} {F T : α → Prop}
    (b : Host B) (tf : TriangleFreeOn B allV) :
    (∃ K, (∀ x y, K x y → B x y) ∧
      (∀ x y, B x y → ¬ K x y → F x ∧ F y) ∧
      pairCount d (fun x y => B x y ∧ ¬ K x y) ≤ budget ∧ LastWorks d K C T) ↔
    (∀ x y, B x y → T x → T y → F x ∧ F y) ∧
      pairCount d (fun x y => B x y ∧ T x ∧ T y) ≤ budget ∧
      Capped (prune B T) d.card C allV ∧ Hits B d.card C allV T := by
  apply one_row_erasure_iff b tf (fun U => pairCount d U ≤ budget)
  intro U V sub pay
  exact Nat.le_trans (weight_mono (pairs d.labels) (fun p => U p.1 p.2)
    (fun p => V p.1 p.2) (fun p => sub p.1 p.2)) pay

end Erdos151.RamseyRelative.Triple
