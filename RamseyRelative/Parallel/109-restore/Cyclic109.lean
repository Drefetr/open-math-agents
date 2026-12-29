import SiteBase109
import Trim109

/-! Two ranks for arbitrarily many groups. Each earlier group is matched
to each later one by the same three-cycle. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.DegreeThree (Independent)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_cons weight_nil weight_map weight_append)

abbrev Cyclic (t : Nat) := Sum (Fin 3) (Fin t × Fin 3)

variable {t : Nat}

private def shift (a : Fin 3) : Fin 3 := ⟨(a.val + 1) % 3, by omega⟩

private def cycAdj : Cyclic t → Cyclic t → Prop
  | .inl a, .inl b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  | .inl a, .inr (_, b) => a = b
  | .inr (_, b), .inl a => a = b
  | .inr (i, a), .inr (j, b) => (i < j ∧ shift a = b) ∨ (j < i ∧ shift b = a)

private def cycGraph (t : Nat) : Graph (Cyclic t) where
  adj := cycAdj
  symm := by
    rintro (a|⟨i, a⟩) (b|⟨j, b⟩)
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    · exact id
    · exact id
    · exact Or.symm
  loopless := by
    rintro (a|⟨i, a⟩) h <;> simp only [cycAdj] at h <;> omega

private theorem cycTri (x y z : Cyclic t) : ¬ Triangle (cycGraph t) x y z := by
  have move : ∀ a : Fin 3, shift a ≠ a := by decide +kernel
  have step : ∀ a b c : Fin 3, shift a = b → shift a = c → shift b = c → False :=
    by decide +kernel
  rintro ⟨u, v, w⟩
  rcases x with a|⟨i, a⟩ <;> rcases y with b|⟨j, b⟩ <;> rcases z with c|⟨k, c⟩
  all_goals simp only [cycGraph, cycAdj] at u v w
  · omega
  · omega
  · omega
  · subst_vars
    rcases w with ⟨_, e⟩|⟨_, e⟩ <;> exact move _ e
  · omega
  · subst_vars
    rcases v with ⟨_, e⟩|⟨_, e⟩ <;> exact move _ e
  · subst_vars
    rcases u with ⟨_, e⟩|⟨_, e⟩ <;> exact move _ e
  · rcases u with ⟨lt₁, xy⟩|⟨lt₁, yx⟩ <;> rcases v with ⟨lt₂, xz⟩|⟨lt₂, zx⟩ <;>
      rcases w with ⟨lt₃, yz⟩|⟨lt₃, zy⟩
    · exact step _ _ _ xy xz yz
    · exact step _ _ _ xz xy zy
    · exact Nat.lt_asymm lt₂ (Nat.lt_trans lt₁ lt₃)
    · exact step _ _ _ zx zy xy
    · exact step _ _ _ yx yz xz
    · exact Nat.lt_asymm lt₂ (Nat.lt_trans lt₃ lt₁)
    · exact step _ _ _ yz yx zx
    · exact step _ _ _ zy zx yx

/-- The three empty sites have edge 01. Empty site a sees copy a of every group. -/
def cyclicSites (t : Nat) : Sites (Fin t) (Cyclic t) where
  net := cycGraph t
  owner := Sum.elim (fun _ => none) (fun z => some z.1)
  free := cycTri
  mates := by
    rintro (a|⟨i, a⟩) (b|⟨j, b⟩) k hi hj h
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, Option.some.injEq] at hi hj
    all_goals try contradiction
    simp only [cycGraph, cycAdj] at h
    omega

def cyclicEnum (t : Nat) : Enumeration (Cyclic t) :=
  (indices 3).sum (prodEnum (indices t) (indices 3))

private theorem triple_count (P : Fin t → Prop) :
    (prodEnum (indices t) (indices 3)).card (fun z => P z.1) = (indices t).card P * 3 := by
  let e := indices 3
  have zero : weight (fun _ => False) e.labels = 0 := card_empty e
  have three : weight (fun _ => True) e.labels = 3 := card_indices 3
  change (prodEnum (indices t) e).card _ = _
  unfold Enumeration.card prodEnum
  dsimp only
  induction (indices t).labels with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, weight_append, weight_map, ih, weight_cons, Nat.add_mul]
    by_cases hi : P i <;> simp [hi, zero, three]

private theorem cycCopies (i : Fin t) :
    (cyclicEnum t).card (fun s => (cyclicSites t).owner s = some i) = 3 := by
  unfold cyclicEnum
  rw [Enumeration.card_sum]
  have empty : (fun _ : Fin 3 => (none : Option (Fin t)) = some i) = (fun _ => False) :=
    by simp
  have one : (fun j => some j = some i) =
      Erdos151.RamseyRelative.DegreeThree.Insert i (fun _ => False) := by
    funext j
    simp [Erdos151.RamseyRelative.DegreeThree.Insert]
  change (indices 3).card (fun _ => none = some i) +
    (prodEnum (indices t) (indices 3)).card (fun z => some z.1 = some i) = 3
  rw [empty, card_empty, triple_count (fun j => some j = some i), one,
    Enumeration.counts _ _ _ (fun bad => bad), card_empty]

private def W (B : Cyclic t → Prop) (a : Fin 3) := B (.inl a)
private def row (B : Cyclic t → Prop) (i : Fin t) (a : Fin 3) := B (.inr (i,a))
private noncomputable def occ (B : Cyclic t → Prop) (i : Fin t) :=
  (indices 3).card (row B i)

variable {B : Cyclic t → Prop}

private theorem voidW (ind : Independent (cyclicSites t).net.adj B) :
    (indices 3).card (W B) ≤ 2 := by
  have miss : ∃ a, ¬ W B a := by
    by_cases h : W B 0
    · exact ⟨1, fun k => ind _ _ h k (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨0, h⟩
  obtain ⟨a, ha⟩ := miss
  have le := (indices 3).mono (Erdos151.RamseyRelative.DegreeThree.Insert a (W B))
    allV (fun _ _ => trivial)
  rw [Enumeration.counts _ _ _ ha, card_indices] at le
  omega

private theorem matching (A D : Fin 3 → Prop) (f : Fin 3 → Fin 3) (inj : Function.Injective f)
    (off : ∀ a, A a → ¬ D (f a)) :
    (indices 3).card A + (indices 3).card D ≤ 3 := by
  have le := card_le_of_inj (indices 3) (indices 3)
    (Q := fun a => ¬ D a) inj off
  have eq := card_comp (indices 3) D
  rw [card_indices] at eq
  omega

private theorem pair_count (ind : Independent (cyclicSites t).net.adj B) (i j : Fin t)
    (ne : i ≠ j) : occ B i + occ B j ≤ 3 := by
  have inj : Function.Injective shift := by
    have h : ∀ a b, shift a = shift b → a = b := by decide +kernel
    exact fun {_ _} => h _ _
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun eq => ne (Fin.ext eq)) with lt | gt
  · exact matching _ _ shift inj (fun _ x y => ind _ _ x y (.inl ⟨lt, rfl⟩))
  · rw [Nat.add_comm]
    exact matching _ _ shift inj (fun _ x y => ind _ _ x y (.inl ⟨gt, rfl⟩))

private theorem empty_count (ind : Independent (cyclicSites t).net.adj B) (i : Fin t) :
    (indices 3).card (W B) + occ B i ≤ 3 :=
  matching _ _ id (fun _ _ e => e) (fun _ x y => ind _ _ x y rfl)

private noncomputable def blocks (B : Cyclic t → Prop) (l : List (Fin t)) :=
  weight (fun z => B (.inr z))
    (l.flatMap fun i => (indices 3).labels.map (Prod.mk i))

private theorem blocks_cons (i : Fin t) (l : List (Fin t)) :
    blocks B (i :: l) = occ B i + blocks B l := by
  unfold blocks
  rw [List.flatMap_cons, weight_append, weight_map]
  rfl

private theorem unused (i : Fin t) (hu : ¬ used (cyclicSites t) B i) : occ B i = 0 := by
  have empty : row B i = (fun _ => False) := by
    funext a
    exact propext ⟨fun h => hu ⟨.inr (i,a), h, rfl⟩, False.elim⟩
  unfold occ
  rw [empty, card_empty]

open Classical in
private theorem small_bound (l : List (Fin t)) (small : ∀ i ∈ l, occ B i ≤ 1) :
    blocks B l ≤ weight (used (cyclicSites t) B) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [blocks_cons, weight_cons]
    refine Nat.add_le_add ?_ (ih fun j hj => small j (List.mem_cons_of_mem _ hj))
    split
    · exact small i List.mem_cons_self
    · next h => exact Nat.le_of_eq (unused i h)

open Classical in
/-- A group using two or more sites forces all the others to use at most one.
Its own count together with the empty sites is at most three. -/
private theorem budget (ind : Independent (cyclicSites t).net.adj B)
    (l : List (Fin t)) (nd : l.Nodup) :
    (indices 3).card (W B) + blocks B l ≤ weight (used (cyclicSites t) B) l + 2 := by
  induction l with
  | nil =>
    change (indices 3).card (W B) + 0 ≤ 0 + 2
    exact voidW ind
  | cons i l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have rest := ih tail
    rw [blocks_cons, weight_cons]
    split
    · by_cases few : occ B i ≤ 1
      · omega
      have small : ∀ j ∈ l, occ B j ≤ 1 := by
        intro j hj
        have pair := pair_count ind i j (fun eq => fresh (eq.symm ▸ hj))
        omega
      have bound := small_bound l small
      have h := empty_count ind i
      omega
    · next h => rw [unused i h]; omega

theorem cyclicProfile (t : Nat) :
    Profile (cyclicSites t) (indices t) (cyclicEnum t) 2 (2*t+3) := by
  constructor
  · unfold cyclicEnum
    rw [Enumeration.card_sum]
    change (indices 3).card allV + (prodEnum (indices t) (indices 3)).card
      (fun z => allV z.1) = _
    rw [triple_count allV, card_indices, card_indices]
    omega
  · exact cycCopies
  · intro B ind
    unfold cyclicEnum
    rw [Enumeration.card_sum]
    exact budget ind (indices t).labels (indices t).nodup

#check cyclicProfile
#print axioms cyclicProfile
end Erdos151.Restore109
