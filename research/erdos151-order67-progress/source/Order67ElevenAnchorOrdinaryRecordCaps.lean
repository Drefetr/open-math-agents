import Order67ElevenAnchorGlobalPhysical
import Order67TenAnchorTightLinks

/-! Necessary conditions on ordinary links using only the residue and anchor contacts. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_one_private_link_caps_of_unique
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hp : (privateGroup (G := G) I a).card = 1) :
    let A := tenAnchorLink (G := G) I a
    let U := ordinaryUnique (G := G) I (residue (G := G) I) a
    (1 ≤ U.card → A.card ≤ 3) ∧ (2 ≤ U.card → A.card ≤ 2) := by
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  have hSub : U ⊆ A := fun _ hx => tenAnchorUniqueLink ha hx
  have hPart := card_sdiff_add_card_eq_card hSub
  have hU : U.card ≤ 2 := by
    have h := eleven_anchor_link_unique_budget (J := ∅) hG hNo14 hI hSize ha
      (empty_subset _) (by simp)
    change (∅ : Finset (Fin 67)).card + (privateGroup (G := G) I a).card + U.card ≤ 3 at h
    simp only [card_empty, zero_add, hp] at h
    omega
  have hTwo (hq : 2 ≤ U.card) : A.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A \ U).card by omega)
    have h := eleven_anchor_link_unique_budget (J := {x}) hG hNo14 hI hSize ha
      (singleton_subset_iff.mpr hx) (by simp)
    change ({x} : Finset (Fin 67)).card + (privateGroup (G := G) I a).card + U.card ≤ 3 at h
    simp only [card_singleton, hp] at h
    omega
  refine ⟨?_, hTwo⟩
  intro hq
  by_cases hqTwo : 2 ≤ U.card
  · exact (hTwo hqTwo).trans (by decide)
  have hClique : G.IsClique ((A \ U : Finset (Fin 67)) : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hNot
    have hInd : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro u hu v hv _ huv
      simp only [mem_coe, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact G.irrefl huv
      · exact hNot huv
      · exact hNot huv.symm
      · exact G.irrefl huv
    have h := eleven_anchor_link_unique_budget hG hNo14 hI hSize ha
      (insert_subset hx (singleton_subset_iff.mpr hy)) hInd
    change ({x, y} : Finset (Fin 67)).card + (privateGroup (G := G) I a).card + U.card ≤ 3 at h
    rw [show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne], hp] at h
    have hImpossible : (4 : Nat) ≤ 3 :=
      (Nat.add_le_add_left (show 1 ≤ U.card from hq) 3).trans h
    exact (by decide : ¬ (4 : Nat) ≤ 3) hImpossible
  have hRest : (A \ U).card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨J, hJ, hCard⟩ := exists_subset_card_eq (show 3 ≤ (A \ U).card by omega)
    exact ten_anchor_link_triangle_free (I := I) (a := a) hG
      (hJ.trans sdiff_subset) ⟨fun _ hx _ hy hne => hClique (hJ hx) (hJ hy) hne, hCard⟩
  change A.card ≤ 3
  omega

def elevenUniqueLinkSizeCheck {z : Nat} (p anchor : Fin 11 → Nat) : Bool :=
  elevenAllFin 11 fun k =>
    if p k = 1 then
      let q := (elevenGlobalUniqueSet (z := z) anchor k).card
      let s := (maskFinset (n := z) (anchor k)).card
      decide ((1 ≤ q → s ≤ 3) ∧ (2 ≤ q → s ≤ 2))
    else true

open Classical in
theorem eleven_actual_unique_link_size_check
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (g : Fin 11 ≃ (I : Set (Fin 67))) :
    elevenUniqueLinkSizeCheck (z := z)
      (fun k => (privateGroup (G := G) I (g k).1).card)
      (fun k => elevenAnchorLinkMask f (g k).1) = true := by
  apply (eleven_all_fin_iff _ _).mpr
  intro k
  let anchor := fun b => elevenAnchorLinkMask f (g b).1
  let U := elevenGlobalUniqueSet (z := z) anchor k
  let p := (privateGroup (G := G) I (g k).1).card
  let s := (maskFinset (n := z) (anchor k)).card
  change (if p = 1 then decide ((1 ≤ U.card → s ≤ 3) ∧ (2 ≤ U.card → s ≤ 2)) else true) = true
  by_cases hp : p = 1
  · rw [if_pos hp, decide_eq_true_eq]
    have hSub : U.map (f.toEmbedding.trans (Function.Embedding.subtype _)) ⊆
        ordinaryUnique (G := G) I (residue (G := G) I) (g k).1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      change i ∈ elevenGlobalUniqueSet (z := z) anchor k at hi
      rw [eleven_global_unique_set_eq] at hi
      exact eleven_anchor_replay_unique_physical f g k hi
    have hQ := card_le_card hSub
    rw [card_map] at hQ
    have hCaps := eleven_one_private_link_caps_of_unique hG hNo14 hI hSize (g k).property hp
    have hLink := eleven_anchor_link_mask_card f (g k).1
    change s = (tenAnchorLink (G := G) I (g k).1).card at hLink
    rw [hLink]
    exact ⟨fun h => hCaps.1 (h.trans hQ), fun h => hCaps.2 (h.trans hQ)⟩
  · simp [hp]

def elevenSizeTwoSharedLinkCheck {z : Nat} (p anchor : Fin 11 → Nat) : Bool :=
  elevenAllFin 11 fun k =>
    if p k = 2 then
      elevenAllFin z fun i => elevenAllFin z fun j =>
        if i ≠ j ∧ (anchor k).testBit i.val = true ∧ (anchor k).testBit j.val = true then
          elevenAnyFin 11 (fun b => decide (b ≠ k ∧
            (anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true))
        else true
    else true

open Classical in
theorem eleven_actual_size_two_shared_link_check
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (g : Fin 11 ≃ (I : Set (Fin 67))) :
    elevenSizeTwoSharedLinkCheck (z := z)
      (fun k => (privateGroup (G := G) I (g k).1).card)
      (fun k => elevenAnchorLinkMask f (g k).1) = true := by
  apply (eleven_all_fin_iff _ _).mpr
  intro k
  let a := (g k).1
  let P := privateGroup (G := G) I a
  let anchor := fun b => elevenAnchorLinkMask f (g b).1
  change (if P.card = 2 then elevenAllFin z (fun i => elevenAllFin z (fun j =>
    if i ≠ j ∧ (anchor k).testBit i.val = true ∧ (anchor k).testBit j.val = true then
      elevenAnyFin 11 (fun b => decide (b ≠ k ∧
        (anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true))
    else true)) else true) = true
  by_cases hp : P.card = 2
  · rw [if_pos hp]
    apply (eleven_all_fin_iff _ _).mpr
    intro i
    apply (eleven_all_fin_iff _ _).mpr
    intro j
    split
    next h =>
      obtain ⟨hne, hi, hj⟩ := h
      have hLink (u : Fin z) (hu : (anchor k).testBit u.val = true) : G.Adj a (f u).1 :=
        (eleven_anchor_link_mask_bit f a u).mp hu
      have hUntouched (u : Fin z) (hu : (anchor k).testBit u.val = true) :
          (f u).1 ∈ tenAnchorUntouched G I P := by
        apply mem_tenAnchorUntouched.mpr
        refine ⟨(f u).property, ?_⟩
        intro t ht hut
        exact (privateGroup_bare ht).2 ⟨(f u).1, (hLink u hu).symm, hut⟩
      have hPair : (f i).1 ≠ (f j).1 := fun heq => hne (f.injective (Subtype.ext heq))
      have hSat : P.card + I.card = 13 := by rw [hp, hSize]
      rcases local_anchor_near_saturated_untouched_pair hNo14 hI (g k).property hSat
        (hUntouched i hi) (hUntouched j hj) hPair with hBare | ⟨b, hb, hBi, hBj⟩
      · exact (hBare.2 ⟨a, hLink i hi, hLink j hj⟩).elim
      · obtain ⟨l, hl⟩ := g.surjective ⟨b, mem_of_mem_erase hb⟩
        have hEq : (g l).1 = b := congrArg Subtype.val hl
        have hNe : l ≠ k := by
          intro h
          subst l
          exact (mem_erase.mp hb).1 hEq.symm
        apply (eleven_any_fin_iff _ _).mpr
        refine ⟨l, decide_eq_true ⟨hNe, ?_, ?_⟩⟩
        · exact (eleven_anchor_link_mask_bit f (g l).1 i).mpr (by simpa only [hEq] using hBi.symm)
        · exact (eleven_anchor_link_mask_bit f (g l).1 j).mpr (by simpa only [hEq] using hBj.symm)
    next => rfl
  · simp [hp]

end Erdos151.Order67
