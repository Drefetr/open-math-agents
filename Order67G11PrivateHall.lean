import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite choice lemma. A candidate used by two members is never
their sole option, and no candidate is used by three distinct members.
Give a unique option weight two and each other option weight one. -/
namespace Erdos151.Order67.G11.PrivatePath
open Finset
open scoped Classical

theorem match_pairs {α β : Type} [Inhabited β] (X : Finset α) (t : α → Finset β)
    (pos : ∀ x ∈ X, (t x).Nonempty)
    (many : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ t x, P ∈ t y → x ≠ y → 2 ≤ (t x).card)
    (three : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ P ∈ t x, P ∈ t y → P ∈ t z →
      x ≠ y → x ≠ z → y ≠ z → False) :
    ∃ ends : α → β, Set.InjOn ends X ∧ ∀ x ∈ X, ends x ∈ t x := by
  let f (i : X) := t i
  let w (i : X) := if (f i).card = 1 then 2 else 1
  have hall (S : Finset X) : S.card ≤ (S.biUnion f).card := by
    let T := S.biUnion f
    have left (i : X) (hi : i ∈ S) : 2 ≤ ∑ P ∈ T, if P ∈ f i then w i else 0 := by
      have sub : f i ⊆ T := subset_biUnion_of_mem f hi
      have eq : T.filter (· ∈ f i) = f i :=
        filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
      rw [← sum_filter,eq,sum_const,smul_eq_mul]
      have h : 0 < (f i).card := card_pos.mpr (pos i i.property)
      unfold w
      split <;> omega
    have right (P : β) (_ : P ∈ T) : (∑ i ∈ S, if P ∈ f i then w i else 0) ≤ 2 := by
      let R := S.filter fun i => P ∈ f i
      rw [← sum_filter]
      change (∑ i ∈ R, w i) ≤ 2
      by_cases one : ∃ i ∈ R, (f i).card = 1
      · obtain ⟨i,hi,h⟩ := one
        have eq : R = {i} := by
          refine Subset.antisymm ?_ (singleton_subset_iff.mpr hi)
          intro j hj
          apply mem_singleton.mpr
          by_contra ne
          have := many i i.property j j.property P (mem_filter.mp hi).2
            (mem_filter.mp hj).2 (fun e => ne (Subtype.ext e.symm))
          change (t i).card = 1 at h
          omega
        simp [eq,w,h]
      have small : R.card ≤ 2 := by
        by_contra! big
        obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp big
        exact three i i.property j j.property k k.property P (mem_filter.mp hi).2
          (mem_filter.mp hj).2 (mem_filter.mp hk).2
          (fun e => ij (Subtype.ext e)) (fun e => ik (Subtype.ext e)) (fun e => jk (Subtype.ext e))
      refine le_trans (b:=∑ _i ∈ R, (1:Nat)) (sum_le_sum ?_) (by simpa using small)
      exact fun i hi => le_of_eq (if_neg (fun h => one ⟨i,hi,h⟩))
    have h := (sum_le_sum left).trans (le_trans (le_of_eq sum_comm) (sum_le_sum right))
    rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
    change S.card ≤ T.card
    omega
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp hall
  refine ⟨fun x => if hx : x ∈ X then g ⟨x,hx⟩ else default,?_,?_⟩
  · intro i hi j hj eq
    simp only [dif_pos (show i ∈ X from hi),dif_pos (show j ∈ X from hj)] at eq
    exact congrArg Subtype.val (inj eq)
  · intro i hi
    simp only [dif_pos hi]
    exact hg ⟨i,hi⟩

#print axioms match_pairs
end Erdos151.Order67.G11.PrivatePath
