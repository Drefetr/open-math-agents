import Prefix19

/-! Invariants evaluated on a walk with specified terminal remainder F. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P F : Finset (Fin n)} {A B : Finset (Fin n) → Fin n → Prop}

def Along (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (k : ℕ)
    (test : Finset (Fin n) → Fin n → Prop) : Prop :=
  ∃ I : Finset (Fin n) → Prop, I univ ∧
    ∀ P l x p, Route C q β G F (P.erase x) l p → (univ \ P).card + (l+1) = k →
      I P → Live G P x →
      (∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) →
      test P x ∧ I (P.erase x)

theorem Along.and (a : Along C q β G F k A) (b : Along C q β G F k B) :
    Along C q β G F k (fun P x => A P x ∧ B P x) := by
  obtain ⟨I,i,h⟩ := a
  obtain ⟨J,j,g⟩ := b
  refine ⟨fun P => I P ∧ J P, ⟨i,j⟩,?_⟩
  intro P l x p next len st hx least
  obtain ⟨ha,ia⟩ := h P l x p next len st.1 hx least
  obtain ⟨hb,ib⟩ := g P l x p next len st.2 hx least
  exact ⟨⟨ha,hb⟩,ia,ib⟩

theorem Route.sub (r : Route C q β G F P k p) : F ⊆ P := by
  induction r with
  | stop => exact erase_subset ..
  | step _ _ _ ih => exact ih.trans (erase_subset ..)

theorem Route.erased (r : Route C q β G F P k p) : univ \ P ⊆ univ \ F := by
  intro x hx
  exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hx).2 (r.sub h)⟩

theorem Route.survive (r : Route C q β G F P k p) :
    q-1 ≤ (liveSet G P \ (univ \ F)).card := by
  induction r with
  | @stop P x hx lo en rule =>
    have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
    have count := card_erase_add_one live
    apply le_trans (show q-1 ≤ ((liveSet G P).erase x).card by omega)
    apply card_le_card
    intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    exact mem_sdiff.mpr ⟨mem,fun bad => (mem_sdiff.mp bad).2
      (mem_erase.mpr ⟨ne,(mem_filter.mp mem).1⟩)⟩
  | @step F P l x p hx least next ih =>
    exact ih.trans (card_le_card (sdiff_subset_sdiff (liveSet_subset (erase_subset x P))
      (Subset.refl _)))

theorem Route.outside (r : Route C q β G F P k p) (sub : univ \ F ⊆ liveSet G univ) :
    univ \ liveSet G univ ⊆ P := by
  intro x hx
  by_contra miss
  exact (mem_sdiff.mp hx).2 (sub (r.erased (mem_sdiff.mpr ⟨mem_univ _,miss⟩)))

#print axioms Route.survive
end
end Erdos151.Adaptive
