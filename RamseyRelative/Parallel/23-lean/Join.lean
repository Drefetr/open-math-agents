import Obstruction

/-!
Adapter for the finite model of Parallel/11-lean/SevenSites.lean.
Use its sites, rows, region and avoidance predicates. The site relation
is a parameter throughout. Only the triangle criterion requires the
site graph to be triangle-free. Graph properties are local to the region.
-/

namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct hiding graph independent_iff Occupation cap_iff Legal triangle_iff

variable {α : Type}

def graph (B : Site → Site → Prop) (J : α → α → Prop) (R : Rows α) : Sum Site α → Sum Site α → Prop
  | .inl a, .inl b => B a b
  | .inl a, .inr i => R a i
  | .inr i, .inl a => R a i
  | .inr i, .inr j => J i j

variable {B : Site → Site → Prop} {J : α → α → Prop} {R : Rows α}
    {P : α → Prop} {d : Enumeration α} {C : Nat}

theorem region_card (d : Enumeration α) (P : α → Prop) :
    (sites.sum d).card (region P) = d.card P + 7 := by
  rw [Enumeration.card_sum, Nat.add_comm]
  have seven : sites.card (fun _ => True) = 7 := by
    simp [sites, Enumeration.card]
  exact congrArg (d.card P + ·) seven

theorem exterior_iff (i j : α) : graph B J R (.inr i) (.inr j) ↔ J i j :=
  Iff.rfl

theorem graph_symm (bs : ∀ a b, B a b → B b a)
    (js : ∀ i j, P i → P j → J i j → J j i) :
    ∀ a b, region P a → region P b → graph B J R a b → graph B J R b a := by
  intro a b ha hb ab
  cases a with
  | inl s =>
    cases b with
    | inl q => exact bs s q ab
    | inr _ => exact ab
  | inr i =>
    cases b with
    | inl _ => exact ab
    | inr j => exact js i j ha hb ab

theorem graph_irr (bi : ∀ a, ¬ B a a) (ji : ∀ i, P i → ¬ J i i) :
    ∀ a, region P a → ¬ graph B J R a a := by
  intro a ha
  cases a with
  | inl s => exact bi s
  | inr i => exact ji i ha

theorem independent_iff (D : Sum Site α → Prop) :
    Independent (graph B J R) D ↔
      Independent B (fun s => D (.inl s)) ∧
      Independent J (fun i => D (.inr i)) ∧
      Avoids R (fun s => D (.inl s)) (fun i => D (.inr i)) := by
  constructor
  · intro h
    exact ⟨fun a b => h (.inl a) (.inl b), fun i j => h (.inr i) (.inr j),
      fun a ha i hi => h (.inl a) (.inr i) ha hi⟩
  · rintro ⟨ss, ii, si⟩ a b ha hb
    cases a with
    | inl s =>
      cases b with
      | inl r => exact ss s r ha hb
      | inr i => exact si s ha i hb
    | inr i =>
      cases b with
      | inl s => exact si s hb i ha
      | inr j => exact ii i j ha hb

/-- Quantifying over all independent residual I expresses the alpha
inequality without selecting a maximum, including when S is empty. -/
def Occupation (B : Site → Site → Prop) (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (R : Rows α) : Prop :=
  ∀ S I, Independent B S → Inside I P → Independent J I →
    Avoids R S I → sites.card S + d.card I ≤ C

theorem cap_iff :
    Capped (graph B J R) (sites.sum d).card C (region P) ↔ Occupation B d J P C R := by
  constructor
  · intro cap S I ss ip ii si
    let D : Sum Site α → Prop := Sum.elim S I
    have sub : Inside D (region P) := by
      intro a ha
      cases a with
      | inl _ => trivial
      | inr i => exact ip i ha
    have h := cap D sub ((independent_iff D).mpr ⟨ss, ii, si⟩)
    rw [Enumeration.card_sum] at h
    exact h
  · intro occ D sub ind
    obtain ⟨ss, ii, si⟩ := (independent_iff D).mp ind
    rw [Enumeration.card_sum]
    exact occ _ _ ss (fun i => sub (.inr i)) ii si

/-- The two mixed triangle tests. -/
structure Legal (B : Site → Site → Prop) (J : α → α → Prop) (R : Rows α) : Prop where
  free : ∀ s, Independent J (R s)
  sep : ∀ a b, B a b → Apart (R a) (R b)

theorem triangle_iff (siteTF : TriangleFreeOn B (fun _ => True))
    (sub : ∀ s, Inside (R s) P) :
    TriangleFreeOn (graph B J R) (region P) ↔ TriangleFreeOn J P ∧ Legal B J R := by
  constructor
  · intro tf
    refine ⟨fun i j k => tf (.inr i) (.inr j) (.inr k), ?_, ?_⟩
    · intro s i j si sj ij
      exact tf (.inl s) (.inr i) (.inr j) trivial (sub s i si) (sub s j sj) si ij sj
    · intro a b ab i ai bi
      exact tf (.inl a) (.inl b) (.inr i) trivial trivial (sub a i ai) ab bi ai
  · rintro ⟨tf, law⟩ a b c ha hb hc ab bc ca
    cases a with
    | inl s =>
      cases b with
      | inl r =>
        cases c with
        | inl q => exact siteTF s r q trivial trivial trivial ab bc ca
        | inr i => exact law.sep s r ab i ca bc
      | inr i =>
        cases c with
        | inl r => exact law.sep r s ca i bc ab
        | inr j => exact law.free s i j ab ca bc
    | inr i =>
      cases b with
      | inl s =>
        cases c with
        | inl r => exact law.sep s r bc i ab ca
        | inr j => exact law.free s j i bc ab ca
      | inr j =>
        cases c with
        | inl s => exact law.free s i j ca bc ab
        | inr k => exact tf i j k ha hb hc ab bc ca

end Erdos151.RamseyRelative.Repair
