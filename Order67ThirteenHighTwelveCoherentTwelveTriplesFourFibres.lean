import Order67ThirteenHighTwelveCoherentTripleFibresDivisible

/-! Twelve points in coherent triples give four distinct disjoint fibres. -/
namespace Erdos151.Order67.AfterIsolation
open Finset
open scoped Classical

theorem coherent_twelve_triples_four_fibres {α : Type*} [DecidableEq α]
    (Y : Finset α) (hY : Y.card = 12) (f : α → Finset α)
    (hSelf : ∀ x ∈ Y, x ∈ f x) (hSub : ∀ x ∈ Y, f x ⊆ Y)
    (hCard : ∀ x ∈ Y, (f x).card = 3)
    (hCoherent : ∀ x ∈ Y, ∀ y ∈ f x, f y = f x) :
    ∃ R : Fin 4 → Finset α,
      (∀ i, (R i).card = 3) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      (∀ i, ∃ x ∈ Y, R i = f x) ∧
      (∀ x ∈ Y, ∃ i, x ∈ R i) := by
  let F := Y.image f
  have hFdis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    exact hAB ((hCoherent a ha z hza).symm.trans (hCoherent b hb z hzb))
  have hUnion : F.biUnion id = Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨A,hA,hzA⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      exact hSub x hx hzA
    · intro hz
      exact mem_biUnion.mpr ⟨f z,mem_image.mpr ⟨z,hz,rfl⟩,hSelf z hz⟩
  have hEach : ∀ A ∈ F, A.card = 3 := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact hCard x hx
  have hCount : Y.card = 3 * F.card := by
    calc
      Y.card = (F.biUnion id).card := by rw [hUnion]
      _ = ∑ A ∈ F, A.card := by
        change (F.biUnion (fun x => x)).card = _
        rw [card_biUnion hFdis]
      _ = ∑ _A ∈ F, (3 : Nat) := sum_congr rfl hEach
      _ = 3 * F.card := by simp [Nat.mul_comm]
  have hFcard : F.card = 4 := by omega
  let e : Fin 4 ≃ ↥F := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hFcard)).symm
  let R (i : Fin 4) : Finset α := (e i).val
  have hRmem (i : Fin 4) : R i ∈ F := (e i).property
  have hRne (i j : Fin 4) (hij : i ≠ j) : R i ≠ R j := by
    intro heq
    apply hij
    apply e.injective
    exact Subtype.ext heq
  refine ⟨R,?_,?_,?_,?_⟩
  · intro i
    exact hEach (R i) (hRmem i)
  · intro i j hij
    exact hFdis (R i) (hRmem i) (R j) (hRmem j) (hRne i j hij)
  · intro i
    obtain ⟨x,hx,heq⟩ := mem_image.mp (hRmem i)
    exact ⟨x,hx,heq.symm⟩
  · intro x hx
    have hxF : f x ∈ F := mem_image.mpr ⟨x,hx,rfl⟩
    let i := e.symm ⟨f x,hxF⟩
    have hi : R i = f x := by
      change (e (e.symm ⟨f x,hxF⟩)).val = f x
      rw [Equiv.apply_symm_apply]
    exact ⟨i,hi.symm ▸ hSelf x hx⟩

#print axioms coherent_twelve_triples_four_fibres
end Erdos151.Order67.AfterIsolation
