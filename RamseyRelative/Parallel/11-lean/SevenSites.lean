import FiniteCount

/-!
The direct seven-site graph on one exterior J restricted to P.
Rows are always the actual rows after any edits.
-/

namespace Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components

inductive Site where
  | x | y | z | u | v | w | t
  deriving DecidableEq

open Site

def sites : Enumeration Site where
  labels := [x, y, z, u, v, w, t]
  nodup := by decide
  covers := by intro s; cases s <;> decide

def edge : Site → Site → Bool
  | x, y | y, x | y, z | z, y
  | x, v | v, x | z, v | v, z
  | y, t | t, y | u, v | v, u
  | v, w | w, v | w, t | t, w
  | t, u | u, t => true
  | _, _ => false

abbrev Adj (a b : Site) : Prop := edge a b = true

theorem adj_symm (a b : Site) : Adj a b → Adj b a := by
  cases a <;> cases b <;> decide

theorem adj_irr (a : Site) : ¬ Adj a a := by
  cases a <;> decide

set_option maxHeartbeats 800000 in
theorem neighbours_independent (s : Site) : Independent Adj (Adj s) := by
  intro a b
  cases s <;> cases a <;> cases b <;> decide

noncomputable def degree (s : Site) := sites.card (Adj s)

theorem degree_y : degree y = 3 := by
  simp [degree, sites, Enumeration.card, Adj, edge]

theorem degree_v : degree v = 4 := by
  simp [degree, sites, Enumeration.card, Adj, edge]

def pairYV (s : Site) : Prop := s = y ∨ s = v

theorem pairYV_independent : Independent Adj pairYV := by
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem card_pairYV : sites.card pairYV = 2 := by
  simp [sites, Enumeration.card, pairYV]

variable {α : Type}

abbrev Rows (α : Type) := Site → α → Prop

def graph (J : α → α → Prop) (R : Rows α) : Sum Site α → Sum Site α → Prop
  | .inl a, .inl b => Adj a b
  | .inl a, .inr i => R a i
  | .inr i, .inl a => R a i
  | .inr i, .inr j => J i j

def region (P : α → Prop) : Sum Site α → Prop
  | .inl _ => True
  | .inr i => P i

/-- I avoids the union of the occupied rows. -/
def Avoids (R : Rows α) (S : Site → Prop) (I : α → Prop) : Prop :=
  ∀ s, S s → Apart I (R s)

variable {J : α → α → Prop} {R : Rows α} {P : α → Prop}
    {d : Enumeration α} {C : Nat}

theorem independent_iff (D : Sum Site α → Prop) :
    Independent (graph J R) D ↔
      Independent Adj (fun s => D (.inl s)) ∧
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
def Occupation (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (R : Rows α) : Prop :=
  ∀ S I, Independent Adj S → Inside I P → Independent J I →
    Avoids R S I → sites.card S + d.card I ≤ C

theorem cap_iff :
    Capped (graph J R) (sites.sum d).card C (region P) ↔ Occupation d J P C R := by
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
structure Legal (J : α → α → Prop) (R : Rows α) : Prop where
  free : ∀ s, Independent J (R s)
  sep : ∀ a b, Adj a b → Apart (R a) (R b)

theorem triangle_iff (sub : ∀ s, Inside (R s) P) :
    TriangleFreeOn (graph J R) (region P) ↔ TriangleFreeOn J P ∧ Legal J R := by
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
        | inl q => exact neighbours_independent s r q ab (adj_symm q s ca) bc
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

structure Fits (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (R : Rows α) : Prop where
  sub : ∀ s, Inside (R s) P
  legal : Legal J R
  occ : Occupation d J P C R

theorem fits_of_graph (sub : ∀ s, Inside (R s) P)
    (tf : TriangleFreeOn (graph J R) (region P))
    (cap : Capped (graph J R) (sites.sum d).card C (region P)) :
    Fits d J P C R :=
  ⟨sub, ((triangle_iff sub).mp tf).2, cap_iff.mp cap⟩

theorem row_neighbours_independent (law : Legal J R) (s : Site) :
    Independent (graph J R) (Sum.elim (Adj s) (R s)) :=
  (independent_iff _).mpr
    ⟨neighbours_independent s, law.free s, fun a sa => law.sep s a sa⟩

theorem row_degree (h : Fits d J P C R) (s : Site) :
    d.card (R s) + degree s ≤ C := by
  rw [Nat.add_comm]
  exact h.occ (Adj s) (R s) (neighbours_independent s) (h.sub s) (h.legal.free s)
    (fun a sa => h.legal.sep s a sa)

theorem y_bound (h : Fits d J P C R) : d.card (R y) ≤ C - 3 := by
  have hy := row_degree h y
  rw [degree_y] at hy
  omega

theorem v_bound (h : Fits d J P C R) : d.card (R v) ≤ C - 4 := by
  have hv := row_degree h v
  rw [degree_v] at hv
  omega

theorem pair_hits_tops (h : Fits d J P C R) :
    Hits J d.card (C - 1) P (BothRows (R y) (R v)) := by
  intro I ip ii sz
  apply Classical.byContradiction
  intro miss
  have avoid : Avoids R pairYV I := by
    intro s hs i hi ri
    rcases hs with rfl | rfl
    · exact miss ⟨i, hi, Or.inl ri⟩
    · exact miss ⟨i, hi, Or.inr ri⟩
  have bound := h.occ pairYV I pairYV_independent ip ii avoid
  rw [card_pairYV, sz] at bound
  omega

end Erdos151.RamseyRelative.Direct
