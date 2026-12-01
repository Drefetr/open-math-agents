import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! The four-choice overlap obstruction used at seven order-twelve marks. -/

namespace Erdos151.Order67

open Finset
open scoped BigOperators

private theorem three_dvd_of_closed_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (neighbors : α → Finset α) (hself : ∀ a, a ∉ neighbors a)
    (hcard : ∀ a, (neighbors a).card = 2)
    (hsymm : ∀ {a b}, b ∈ neighbors a → a ∈ neighbors b)
    (hclosed : ∀ {a b c}, b ∈ neighbors a → c ∈ neighbors a → b ≠ c → b ∈ neighbors c) :
    3 ∣ Fintype.card α := by
  let closed (a : α) := insert a (neighbors a)
  have hclosedCard (a : α) : (closed a).card = 3 := by
    simp [closed, card_insert_of_notMem (hself a), hcard a]
  have same {a b : α} (hb : b ∈ closed a) : closed b = closed a := by
    by_cases hba : b = a
    · subst b
      rfl
    have hbn : b ∈ neighbors a := (mem_insert.mp hb).resolve_left hba
    have hsub : closed a ⊆ closed b := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hcn
      · exact mem_insert_of_mem (hsymm hbn)
      · by_cases hcb : c = b
        · subst c
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (hclosed hcn hbn hcb)
    exact (eq_of_subset_of_card_le hsub (by simp [hclosedCard])).symm
  let parts := (univ : Finset α).image closed
  have cover : parts.biUnion id = univ := by
    apply eq_univ_iff_forall.mpr
    intro a
    exact mem_biUnion.mpr ⟨closed a, mem_image_of_mem _ (mem_univ _), mem_insert_self _ _⟩
  have hdisjoint : (↑parts : Set (Finset α)).PairwiseDisjoint id := by
    intro p hp q hq hpq
    change Disjoint p q
    rw [disjoint_left]
    intro a hap haq
    obtain ⟨x, _, rfl⟩ := mem_image.mp (show p ∈ parts from hp)
    obtain ⟨y, _, rfl⟩ := mem_image.mp (show q ∈ parts from hq)
    exact hpq ((same hap).symm.trans (same haq))
  have hparts (p : Finset α) (hp : p ∈ parts) : p.card = 3 := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    exact hclosedCard a
  refine ⟨parts.card, ?_⟩
  rw [← card_univ, ← cover, card_biUnion hdisjoint]
  change (∑ p ∈ parts, p.card) = 3 * parts.card
  rw [sum_const_nat hparts, Nat.mul_comm]

/-- Seven marks cannot each choose four others if a chosen pair has at most one
common choice. In the terminal argument one shared lower eight uses the other
available entrant slot, leaving room for only one common mark. -/
theorem no_seven_four_choice_overlap {α : Type*} [Fintype α] [DecidableEq α]
    (horder : Fintype.card α = 7) (chosen : α → Finset α)
    (hself : ∀ a, a ∉ chosen a) (hcard : ∀ a, (chosen a).card = 4)
    (hoverlap : ∀ {a b}, b ∈ chosen a → ((chosen a) ∩ (chosen b)).card ≤ 1) : False := by
  have union_full {a b : α} (hb : b ∈ chosen a) : chosen a ∪ chosen b = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have hsum := card_union_add_card_inter (chosen a) (chosen b)
    rw [hcard a, hcard b] at hsum
    rw [card_univ, horder]
    have hi := hoverlap hb
    omega
  have symm {a b : α} (hb : b ∈ chosen a) : a ∈ chosen b := by
    have ha : a ∈ chosen a ∪ chosen b := by rw [union_full hb]; exact mem_univ _
    exact (mem_union.mp ha).resolve_left (hself a)
  let omitted (a : α) := (univ.erase a) \ chosen a
  have homit (a b : α) : b ∈ omitted a ↔ b ≠ a ∧ b ∉ chosen a := by
    simp [omitted]
  have hselfOmitted (a : α) : a ∉ omitted a := by simp [homit]
  have hcardOmitted (a : α) : (omitted a).card = 2 := by
    have hsub : chosen a ⊆ univ.erase a := by
      intro b hb
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro heq
      rw [heq] at hb
      exact hself a hb
    change ((univ.erase a) \ chosen a).card = 2
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), card_univ,
      horder, hcard a]
  have hsymmOmitted {a b : α} (hb : b ∈ omitted a) : a ∈ omitted b := by
    obtain ⟨hne, hnot⟩ := (homit a b).mp hb
    exact (homit b a).mpr ⟨hne.symm, fun h => hnot (symm h)⟩
  have hclosed {a b c : α} (hb : b ∈ omitted a) (hc : c ∈ omitted a) (hne : b ≠ c) :
      b ∈ omitted c := by
    refine (homit c b).mpr ⟨hne, ?_⟩
    intro hbc
    have ha : a ∈ chosen c ∪ chosen b := by rw [union_full hbc]; exact mem_univ _
    rcases mem_union.mp ha with hac | hab
    · exact ((homit c a).mp (hsymmOmitted hc)).2 hac
    · exact ((homit b a).mp (hsymmOmitted hb)).2 hab
  have hdiv := three_dvd_of_closed_pairs omitted hselfOmitted hcardOmitted
    hsymmOmitted hclosed
  rw [horder] at hdiv
  omega

end Erdos151.Order67
