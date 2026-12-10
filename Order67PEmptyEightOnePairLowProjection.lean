import Order67PEmptyEightOnePairLowMasks

/-! Transfer graph contacts to the finite one-pair incidence calculation. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem eight_one_pair_mask_cap
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)} {x : Fin 67}
    {f : Fin 8 → Fin 67} (hf : Function.Injective f) (T : Finset (Fin 8))
    (hJ : ∀ i ∈ T, f i ∈ J) :
    (univ.filter (fun i => Bare G x (f i)) ∩ T).card ≤ bareContacts G J x := by
  let A := univ.filter (fun i => Bare G x (f i)) ∩ T
  have hSub : A.image f ⊆ J.filter (Bare G x) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hiBare,hiT⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hJ i hiT,(mem_filter.mp hiBare).2⟩
  have h := card_le_card hSub
  rw [card_image_of_injective _ hf] at h
  exact h

open Classical in
theorem eight_one_pair_mask_cap_add_one
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)} {x u : Fin 67}
    {f : Fin 8 → Fin 67} (hf : Function.Injective f) (T : Finset (Fin 8))
    (hJ : ∀ i ∈ T, f i ∈ J) (huJ : u ∈ J) (hxu : Bare G x u) (hu : ∀ i ∈ T, f i ≠ u) :
    (univ.filter (fun i => Bare G x (f i)) ∩ T).card + 1 ≤ bareContacts G J x := by
  let A := univ.filter (fun i => Bare G x (f i)) ∩ T
  have hSub : insert u (A.image f) ⊆ J.filter (Bare G x) := by
    apply insert_subset (mem_filter.mpr ⟨huJ,hxu⟩)
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hiBare,hiT⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hJ i hiT,(mem_filter.mp hiBare).2⟩
  have huNot : u ∉ A.image f := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact hu i (mem_inter.mp hi).2 he
  have h := card_le_card hSub
  rw [card_insert_of_notMem huNot,card_image_of_injective _ hf] at h
  exact h

open Classical in
theorem eight_one_pair_mask_bare_pair_cap
    {G : SimpleGraph (Fin 67)} {x : Fin 67} {f : Fin 8 → Fin 67} {i j : Fin 8}
    (h : Bare G (f i) (f j)) : (univ.filter (fun k => Bare G x (f k)) ∩ {i,j}).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := (mem_inter.mp ha).imp_left mem_filter.mp
  obtain ⟨hb,hb'⟩ := (mem_inter.mp hb).imp_left mem_filter.mp
  rcases mem_insert.mp ha' with ha' | ha' <;> rcases mem_insert.mp hb' with hb' | hb'
  · exact ha'.trans hb'.symm
  · exact (h.2 ⟨x,ha' ▸ ha.2.1,(mem_singleton.mp hb') ▸ hb.2.1⟩).elim
  · exact (h.2 ⟨x,hb' ▸ hb.2.1,(mem_singleton.mp ha') ▸ ha.2.1⟩).elim
  · exact (mem_singleton.mp ha').trans (mem_singleton.mp hb').symm

open Classical in
theorem eight_one_pair_low_masks_impossible
    {G : SimpleGraph (Fin 67)} {D : Finset (Fin 67)} {f : Fin 8 → Fin 67}
    (hD : D.card = 3)
    (hMeet : ∀ i, ∃ x ∈ D, Bare G x (f i))
    (hMask : ∀ x ∈ D, eightOnePairLowMask (univ.filter (fun i => Bare G x (f i)))) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨b,c,hbc,hPair⟩ := card_eq_two.mp (show (D.erase a).card = 2 by rw [card_erase_of_mem ha,hD])
  have hb := mem_of_mem_erase (show b ∈ D.erase a from hPair.symm ▸ mem_insert_self _ _)
  have hc := mem_of_mem_erase
    (show c ∈ D.erase a from hPair.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hThree : D = {a,b,c} := by rw [←insert_erase ha,hPair]
  apply eight_one_pair_low_masks_do_not_cover (hMask a ha) (hMask b hb) (hMask c hc)
  ext i
  simp only [mem_univ,iff_true,mem_union,mem_filter,true_and]
  obtain ⟨x,hx,hxi⟩ := hMeet i
  rw [hThree] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> tauto

#print axioms eight_one_pair_low_masks_impossible
end Erdos151.Order67.ThirteenHighThirteen
