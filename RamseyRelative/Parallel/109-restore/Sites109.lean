import SiteBase109
import Shared93

/-! The two-copy graph and the sixteen sites of 93. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.DegreeThree (Independent Insert Inside)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.Direct (Enumeration)

variable {I : Type}

abbrev Shore (I : Type) := Sum (Fin 1) I
abbrev Twins (I : Type) := Sum (Shore I) (Shore I)

private def cross (x y : Shore I) : Prop := x ≠ y ∨ ∃ k, x = .inl k

private def twinAdj : Twins I → Twins I → Prop
  | .inl x, .inr y => cross x y
  | .inr y, .inl x => cross x y
  | _, _ => False

private def twinGraph (I : Type) : Graph (Twins I) where
  adj := twinAdj
  symm := by
    intro x y
    cases x <;> cases y <;> exact id
  loopless := by
    intro x
    cases x <;> exact id

private theorem twinTri (x y z : Twins I) : ¬ Triangle (twinGraph I) x y z := by
  rintro ⟨xy, xz, yz⟩
  cases x <;> cases y <;> cases z <;>
    first | exact xy | exact xz | exact yz

private theorem shore_bound (d : Enumeration I) (P : I → Prop)
    (A : Shore I → Prop) (a : ∀ i, A (.inr i) → P i) :
    ((indices 1).sum d).card A ≤ d.card P + 1 := by
  rw [Enumeration.card_sum, Nat.add_comm]
  exact Nat.add_le_add (d.mono _ _ a)
    (Nat.le_trans ((indices 1).mono _ allV fun _ _ => trivial) (Nat.le_of_eq (card_indices 1)))

private theorem card_void {X : Type} (d : Enumeration X) (A : X → Prop)
    (none : ¬ ∃ x, A x) : d.card A = 0 := by
  have e : A = (fun _ => False) := funext fun x =>
    propext ⟨fun ax => none ⟨x, ax⟩, False.elim⟩
  rw [e, card_empty]

/-- With both shores occupied, every selected cross pair is a pair of mates.
One shore therefore needs no empty site, and the other contributes at most one. -/
private theorem twinCount (d : Enumeration I) (P : I → Prop)
    (L R : Shore I → Prop) (l : ∀ i, L (.inr i) → P i) (r : ∀ i, R (.inr i) → P i)
    (away : ∀ x y, L x → R y → ¬ cross x y) :
    ((indices 1).sum d).card L + ((indices 1).sum d).card R ≤ d.card P + 1 := by
  let e := (indices 1).sum d
  by_cases hl : ∃ x, L x
  · by_cases hr : ∃ y, R y
    · obtain ⟨x, lx⟩ := hl
      obtain ⟨y, ry⟩ := hr
      have empty : ¬ ∃ k, L (.inl k) := by
        rintro ⟨k, lk⟩
        exact away _ _ lk ry (.inr ⟨k, rfl⟩)
      have left : e.card L ≤ d.card P := by
        rw [Enumeration.card_sum, card_void _ _ empty, Nat.zero_add]
        exact d.mono _ _ l
      have right : e.card R ≤ 1 := by
        have incl : Inside R (Insert x (fun _ => False)) := by
          intro z rz
          exact .inl (Classical.byContradiction fun ne => away x z lx rz (.inl (Ne.symm ne)))
        have h := e.mono _ _ incl
        rw [e.counts x _ (fun bad => bad), card_empty] at h
        exact h
      exact Nat.add_le_add left right
    · rw [card_void _ _ hr, Nat.add_zero]
      exact shore_bound d P L l
  · rw [card_void _ _ hl, Nat.zero_add]
    exact shore_bound d P R r

private def shoreOwner : Shore I → Option I
  | .inl _ => none
  | .inr i => some i

private theorem owned {x : Shore I} {i : I} (h : shoreOwner x = some i) :
    x = .inr i := by
  cases x with
  | inl => cases h
  | inr => exact congrArg Sum.inr (Option.some.inj h)

/-- Complete bipartite except for the pairs of copies of one root. -/
def twinSites (I : Type) : Sites I (Twins I) where
  net := twinGraph I
  owner := Sum.elim shoreOwner shoreOwner
  free := twinTri
  mates := by
    intro x y i hx hy
    cases x <;> cases y
    all_goals
      obtain rfl := owned hx
      obtain rfl := owned hy
    all_goals
      try exact id
    all_goals
      rintro (ne | ⟨_, eq⟩)
      · exact ne rfl
      · cases eq

def twinEnum (d : Enumeration I) : Enumeration (Twins I) :=
  ((indices 1).sum d).sum ((indices 1).sum d)

private theorem shoreCopies (d : Enumeration I) (i : I) :
    ((indices 1).sum d).card (fun x => shoreOwner x = some i) = 1 := by
  rw [Enumeration.card_sum]
  have empty : ¬ ∃ k : Fin 1, shoreOwner (.inl k) = some i := by
    rintro ⟨_, h⟩
    cases h
  rw [card_void _ _ empty, Nat.zero_add]
  have e : (fun x => shoreOwner (.inr x) = some i) = Insert i (fun _ => False) := by
    funext x
    simp [shoreOwner, Erdos151.RamseyRelative.DegreeThree.Insert]
  rw [e, d.counts _ _ (fun bad => bad), card_empty]

theorem twinProfile (d : Enumeration I) :
    Profile (twinSites I) d (twinEnum d) 1 (d.card allV + 2) := by
  constructor
  · unfold twinEnum
    rw [Enumeration.card_sum, Enumeration.card_sum]
    change (indices 1).card allV + d.card allV + ((indices 1).card allV + d.card allV) = _
    rw [card_indices]
    omega
  · intro i
    unfold twinEnum
    rw [Enumeration.card_sum]
    change ((indices 1).sum d).card (fun x => shoreOwner x = some i) +
      ((indices 1).sum d).card (fun x => shoreOwner x = some i) = 1+1
    rw [shoreCopies]
  · intro B ind
    unfold twinEnum
    rw [Enumeration.card_sum]
    apply twinCount
    · exact fun i hi => ⟨.inl (.inr i), hi, rfl⟩
    · exact fun i hi => ⟨.inr (.inr i), hi, rfl⟩
    · exact fun x y hx hy => ind _ _ hx hy

#check twinProfile
#print axioms twinProfile

open Shared93 (link group)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def fourOwner (s : Fin 16) : Option (Fin 4) :=
  if 4 ≤ s.val then some (group s) else none

private def fourGraph : Graph (Fin 16) where
  adj := link
  symm := by
    have h : ∀ i j, link i j → link j i := by decide +kernel
    exact fun {_ _} => h _ _
  loopless := by decide +kernel

/-- The public edge table from 93 with explicit empty sites. -/
def fourSites : Sites (Fin 4) (Fin 16) where
  net := fourGraph
  owner := fourOwner
  free := by
    have h : ∀ x y z, link x y → link x z → ¬ link y z := by decide +kernel
    exact fun x y z t => h x y z t.1 t.2.1 t.2.2
  mates := by
    change ∀ x y i, fourOwner x = some i → fourOwner y = some i → ¬ link x y
    decide +kernel

private theorem countFin {n : Nat} (owner : Fin n → Option I) [DecidableEq I] (i : I) :
    (indices n).card (fun s => owner s = some i) =
      ((List.finRange n).filter fun s => decide (owner s = some i)).length := by
  unfold Enumeration.card indices
  dsimp only
  induction List.finRange n with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : owner x = some i <;> simp [h, ih, Nat.add_comm]

theorem fourProfile : Profile fourSites (indices 4) (indices 16) 2 12 := by
  constructor
  · rw [card_indices, card_indices]
  · intro i
    change (indices 16).card (fun s => fourOwner s = some i) = 2+1
    rw [countFin]
    have h : ∀ j : Fin 4, ((List.finRange 16).filter fun s =>
        decide (fourOwner s = some j)).length = 2+1 := by decide +kernel
    exact h i
  · intro B ind
    let A := used fourSites B
    rw [Nat.add_comm]
    apply (Shared93.profile A).2 _ _ ind
    intro s bs
    by_cases small : s.val < 4
    · exact .inl small
    · refine .inr ⟨s, bs, ?_⟩
      exact if_pos (Nat.le_of_not_lt small)

#check fourProfile
#print axioms fourProfile
end Erdos151.Restore109
