import Trim109
import SiteBase109

/-! Counting the copied marked spokes by their unique owner. -/
namespace Erdos151.Restore109
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons weight_map weight_append)
open Erdos151.RamseyRelative.Components (BothRows)
open Erdos151.RamseyRelative.DegreeThree (Apart)
open Erdos151.RamseyRelative.Gap (card_union card_empty)

variable {I S W : Type}

private theorem rectangle (f : Enumeration S) (d : Enumeration W) (A : S → Prop) (B : W → Prop) :
    (prodEnum f d).card (fun z => A z.1 ∧ B z.2) = f.card A * d.card B := by
  have zero : weight (fun _ => False) d.labels = 0 := card_empty d
  unfold Enumeration.card prodEnum
  dsimp only
  induction f.labels with
  | nil => simp
  | cons s l ih =>
    simp only [List.flatMap_cons, weight_append, weight_map, weight_cons, ih, Nat.add_mul]
    by_cases hs : A s <;> simp [hs, zero]

/-- Every active pair of a group and a contact contributes a whole fibre,
even if that contact is active for other groups as well. -/
theorem copy_count {F : Sites I S} {e : Enumeration I} {f : Enumeration S} {g h : Nat}
    (p : Profile F e f h g) (d : Enumeration W) (N : I → W → Prop) :
    (prodEnum f d).card (fun z => ∃ i, F.owner z.1 = some i ∧ N i z.2) =
      (h + 1) * (prodEnum e d).card (fun z => N z.1 z.2) := by
  let Q := fun (l : List I) (z : S × W) => ∃ i, i ∈ l ∧ F.owner z.1 = some i ∧ N i z.2
  have count (l : List I) (nd : l.Nodup) :
      (prodEnum f d).card (Q l) = (h + 1) * weight (fun z : I × W => N z.1 z.2)
        (l.flatMap fun i => d.labels.map (Prod.mk i)) := by
    induction l with
    | nil => simp [Q, card_empty]
    | cons i l ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
      let A := fun s => F.owner s = some i
      let R := fun z : S × W => A z.1 ∧ N i z.2
      have split : Q (i :: l) = BothRows R (Q l) := by
        funext z
        apply propext
        constructor
        · rintro ⟨j, hj, hj'⟩
          rcases List.mem_cons.mp hj with rfl | hj
          · exact .inl hj'
          · exact .inr ⟨j, hj, hj'⟩
        · rintro (hz | ⟨j, hj, hz⟩)
          · exact ⟨i, List.mem_cons_self, hz⟩
          · exact ⟨j, List.mem_cons_of_mem _ hj, hz⟩
      have dis : Apart R (Q l) := by
        rintro z hz ⟨j, hj, eq, _⟩
        exact fresh (Option.some.inj (eq.symm.trans hz.1) ▸ hj)
      rw [split, card_union _ dis, ih tail]
      dsimp only [R, A]
      rw [rectangle f d (fun s => F.owner s = some i) (N i), p.copies i,
        List.flatMap_cons, weight_append, weight_map, Nat.mul_add]
      rfl
  have full : Q e.labels = (fun z => ∃ i, F.owner z.1 = some i ∧ N i z.2) := by
    funext z
    simp [Q, e.covers]
  rw [← full]
  exact count e.labels e.nodup

#check copy_count
#print axioms copy_count

open Erdos151.RamseyRelative.Gap (image card_image)

variable {V : Type}

def blocks (old : W → V) (root : I → V) (P : W × W → Prop) (B : I × W → Prop)
    (z : V × V) : Prop :=
  image (fun p => (old p.1, old p.2)) P z ∨
  image (fun p => (root p.1, old p.2)) B z ∨
  image (fun p => (old p.2, root p.1)) B z

/-- An ordered count, with the same spoke set in both orientations. -/
theorem block_count (d : Enumeration V) (e : Enumeration I) (w : Enumeration W)
    {old : W → V} {root : I → V} (ho : Function.Injective old) (hr : Function.Injective root)
    (off : ∀ i x, root i ≠ old x) (P : W × W → Prop) (B : I × W → Prop) :
    (prodEnum d d).card (blocks old root P B) =
      (prodEnum w w).card P + 2 * (prodEnum e w).card B := by
  let oo := fun p : W × W => (old p.1, old p.2)
  let ro := fun p : I × W => (root p.1, old p.2)
  let or' := fun p : I × W => (old p.2, root p.1)
  have a : Function.Injective oo :=
    fun _ _ h => Prod.ext (ho (congrArg Prod.fst h)) (ho (congrArg Prod.snd h))
  have b : Function.Injective ro :=
    fun _ _ h => Prod.ext (hr (congrArg Prod.fst h)) (ho (congrArg Prod.snd h))
  have c : Function.Injective or' :=
    fun _ _ h => Prod.ext (hr (congrArg Prod.snd h)) (ho (congrArg Prod.fst h))
  have d₁ : Apart (image oo P) (BothRows (image ro B) (image or' B)) := by
    rintro _ ⟨p, _, rfl⟩ (⟨q, _, h⟩ | ⟨q, _, h⟩)
    · exact off q.1 p.1 (congrArg Prod.fst h)
    · exact off q.1 p.2 (congrArg Prod.snd h)
  have d₂ : Apart (image ro B) (image or' B) := by
    rintro _ ⟨p, _, rfl⟩ ⟨q, _, h⟩
    exact off p.1 q.2 (congrArg Prod.fst h.symm)
  change (prodEnum d d).card (BothRows (image oo P) (BothRows (image ro B) (image or' B))) = _
  rw [card_union _ d₁, card_union _ d₂, card_image _ (prodEnum w w) a,
    card_image _ (prodEnum e w) b, card_image _ (prodEnum e w) c, Nat.two_mul]

#check block_count
#print axioms block_count

end Erdos151.Restore109
