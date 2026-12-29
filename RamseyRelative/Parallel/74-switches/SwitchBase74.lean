import SwitchInput74
import Mathlib.Data.Fintype.Sigma

/-! A finite layer. All cardinalities, including those of the disjoint
pattern fibres, are fixed before choosing a number of layers. -/
namespace Price58.R6.Switches
open Finset Sum
noncomputable section

variable {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
  {Q : Graph (M ⊕ Fin 3)} (K : Input Q T)

private theorem optimum (P : Finset ℕ) :
    ∃ B ⊆ P.biUnion K.part, K.H.Free B ∧
    ∀ A ⊆ P.biUnion K.part, K.H.Free A → A.card ≤ B.card := by
  classical
  let S := (P.biUnion K.part).powerset.filter K.H.Free
  have h : ∅ ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Graph.Free]⟩
  obtain ⟨B,hB,maxB⟩ := exists_max_image S card ⟨_,h⟩
  obtain ⟨sub,free⟩ := mem_filter.mp hB
  exact ⟨B,mem_powerset.mp sub,free,fun A a f => maxB A (mem_filter.mpr ⟨mem_powerset.mpr a,f⟩)⟩

def pick (P : Finset ℕ) := (optimum K P).choose
theorem pick_sub (P : Finset ℕ) : pick K P ⊆ P.biUnion K.part :=
  (optimum K P).choose_spec.1
theorem pick_free (P : Finset ℕ) : K.H.Free (pick K P) :=
  (optimum K P).choose_spec.2.1
theorem pick_max (P : Finset ℕ) (A : Finset T) (sub : A ⊆ P.biUnion K.part)
    (free : K.H.Free A) : A.card ≤ (pick K P).card :=
  (optimum K P).choose_spec.2.2 A sub free

def b (_K : Input Q T) := Fintype.card T + 15 * Fintype.card (M ⊕ Fin 3) + 11
def c := b K * K.O.card + K.c
abbrev Pat := {P : Finset ℕ // P ⊂ K.O}
instance patFinite : Fintype (Pat K) :=
  Fintype.subtype (K.O.powerset.filter (· ⊂ K.O)) (fun P => by
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩)

def surplus (p : Pat K) :=
  c K - (b K * p.val.card + (pick K p.val).card + Fintype.card (M ⊕ Fin 3))

theorem fiber_size (p : Pat K) :
    b K * p.val.card + (pick K p.val).card +
      (Fintype.card (M ⊕ Fin 3) + surplus K p) = c K := by
  have le := Nat.mul_le_mul_left (b K) (show p.val.card + 1 ≤ K.O.card from
    card_lt_card p.property)
  rw [Nat.mul_add,Nat.mul_one] at le
  have hp := card_le_univ (pick K p.val)
  have hb : Fintype.card T + Fintype.card (M ⊕ Fin 3) ≤ b K := by unfold b; omega
  unfold surplus c
  omega

private theorem remaining (p : Pat K) : (K.O \ p.val).Nonempty := by
  obtain ⟨i,hi,out⟩ := not_subset.mp p.property.2
  exact ⟨i,mem_sdiff.mpr ⟨hi,out⟩⟩

def first (p : Pat K) := (K.O \ p.val).min' (remaining K p)
theorem valid (p : Pat K) : first K p ∈ K.O :=
  (mem_sdiff.mp (min'_mem _ (remaining K p))).1
theorem omitted (p : Pat K) : first K p ∉ p.val :=
  (mem_sdiff.mp (min'_mem _ (remaining K p))).2
theorem last_only (p : Pat K) (h : first K p = K.last) (i : ℕ)
    (hi : i ∈ K.O) (ne : i ≠ K.last) : i ∈ p.val := by
  by_contra no
  have le : first K p ≤ i := min'_le _ _ (mem_sdiff.mpr ⟨hi,no⟩)
  exact ne (le_antisymm (K.greatest i hi) (h ▸ le))

abbrev Extra := ↥K.O × Fin (b K)
abbrev Z := Σ p : Pat K, ((M ⊕ Fin 3) ⊕ Fin (surplus K p))
def l := Fintype.card (M ⊕ Fin 3) + Fintype.card T + Fintype.card (Extra K) +
  Fintype.card (Z K) + 1
theorem l_large : Fintype.card (M ⊕ Fin 3) + Fintype.card T + Fintype.card (Extra K) +
    Fintype.card (Z K) ≤ l K := Nat.le_succ _
abbrev Shore := (↥K.O × Bool) × Fin (l K)
abbrev Y := T ⊕ Extra K ⊕ Z K ⊕ Shore K
def k := c K + K.O.card * l K

def bit (P : Finset ℕ) (i : ℕ) := decide (i ∈ P)
def assignZ (z : Z K) : M ⊕ Fin 3 :=
  match z.2 with
  | inl x => x
  | inr j => inr ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩

def assign : Y K → M ⊕ Fin 3
  | inr (inr (inl z)) => assignZ K z
  | _ => inr 0

def contact : Y K → M ⊕ Fin 3 → Prop
  | inl t, x => t = K.marker x
  | inr (inr (inl z)), x => assignZ K z = x
  | _, _ => False

def edge : Y K → Y K → Prop
  | inl t, inl u => K.H.adj t u
  | inl t, inr (inr (inl z)) | inr (inr (inl z)), inl t =>
    t ∈ K.part (first K z.1) ∧ t ≠ K.marker (assignZ K z)
  | inr (inl e), inr (inr (inl z)) | inr (inr (inl z)), inr (inl e) =>
    e.1.val = first K z.1
  | inl t, inr (inr (inr s)) | inr (inr (inr s)), inl t =>
    t ∈ K.part s.1.1.val ∧ s.1.2 = false
  | inr (inl e), inr (inr (inr s)) | inr (inr (inr s)), inr (inl e) =>
    e.1.val = s.1.1.val ∧ s.1.2 = false
  | inr (inr (inl z)), inr (inr (inr s)) | inr (inr (inr s)), inr (inr (inl z)) =>
    s.1.2 ≠ bit z.1.val s.1.1.val
  | inr (inr (inr s)), inr (inr (inr r)) =>
    s.1.1.val = r.1.1.val ∧ s.1.2 ≠ r.1.2
  | _, _ => False

def graph : Graph (Y K) where
  adj := edge K
  symm := by
    rintro (t|e|z|s) (u|d|w|r) h <;> first | exact h | exact K.H.symm h | skip
    exact ⟨h.1.symm,Ne.symm h.2⟩
  loop := by
    rintro (t|e|z|s) h <;> first | exact h | exact K.H.loop _ h | skip
    exact h.2 rfl

def inGroup (i : ℕ) : Y K → Prop
  | inl t => t ∈ K.part i
  | inr (inl e) => e.1.val = i
  | _ => False

def onShore (i : ℕ) (a : Bool) : Y K → Prop
  | inr (inr (inr s)) => s.1.1.val = i ∧ s.1.2 = a
  | _ => False

open Classical in
def group (i : ℕ) := univ.filter (inGroup K i)
open Classical in
def zero (i : ℕ) := univ.filter (onShore K i false)
open Classical in
def one (i : ℕ) := univ.filter (onShore K i true)

theorem mem_group (i : ℕ) (y : Y K) : y ∈ group K i ↔ inGroup K i y := by simp [group]
theorem mem_zero (i : ℕ) (y : Y K) : y ∈ zero K i ↔ onShore K i false y := by simp [zero]
theorem mem_one (i : ℕ) (y : Y K) : y ∈ one K i ↔ onShore K i true y := by simp [one]

end
end Price58.R6.Switches
