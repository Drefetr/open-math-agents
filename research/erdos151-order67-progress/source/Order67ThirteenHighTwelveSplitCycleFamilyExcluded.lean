import Order67ThirteenHighTwelveSplitCycleFamilyTransfer
import Order67ThirteenHighTwelveSplitCyclePrivateLabels

/-! Build the family from physical excesses, retaining the actual witnesses for each grade-nine root. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankElevenLowIncidence (highMask)
open scoped Classical

theorem split_cycle_private_family_impossible {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    (hH : H.card = 13) (hM : M.card = 3) (hMH : M ⊆ H)
    (f : Fin 10 ↪ Fin 67) (hf : univ.image f = H \ M)
    (hEdges : ∀ i j, splitCycleAdjacent i j → Bare G (f i) (f j))
    (E : Finset (Fin 10)) (hPos : 0 < E.card) (hTwo : E.card ≤ 2)
    (hSp : ∀ i, spokes G H (f i) = if i ∈ E then 6 else 7)
    (hp3 : ∀ i ∉ E, 3 ≤ (highBarePrivateFiber G H (f i)).card)
    (hMark : ∀ z ∈ M, spokes G H z = 8 ∧ 1 ≤ (highBarePrivateFiber G H z).card)
    (hGet : ∀ i ∉ E, ∃ A : RegularCycleSupport G H M (f i),
      (∑ l ∈ lows H, ((highMask G H l ∩ A.S).card-2)) +
        (A.S.filter (fun y => spokes G H y = 6)).card ≤ 1) : False := by
  let K (a : Fin 4) := splitPhysicalSupport M f (indexedSplitClass a)
  let loss (S : Finset (Fin 67)) := ∑ l ∈ lows H, ((highMask G H l ∩ S).card-2)
  let F := (univ : Finset (Fin 4)).filter fun a => loss (K a)+(indexedSplitClass a ∩ E).card ≤ 1
  have hE (j : Fin 10) : j ∈ E ↔ spokes G H (f j) = 6 := by
    rw [hSp j]
    by_cases hj : j ∈ E <;> simp [hj]
  have hU (j : Fin 10) : f j ∈ H \ M := hf ▸ mem_image_of_mem f (mem_univ j)
  have row (i : Fin 10) (hi : i ∉ E) : ∃ a ∈ F, i ∉ indexedSplitClass a ∧
      (¬ Disjoint (indexedSplitClass a) E → 4 ≤ (highBarePrivateFiber G H (f i)).card) := by
    obtain ⟨A,hBudget⟩ := hGet i hi
    let T := univ.filter fun j : Fin 10 => f j ∈ A.S
    obtain ⟨hClass,_,hOverlap⟩ := split_support_private_labels A hM f hf hEdges hE
    obtain ⟨a,ha⟩ := split_class_list_has_index hClass
    change indexedSplitClass a = T at ha
    have hEq : K a = A.S := by
      change M ∪ (indexedSplitClass a).image f = A.S
      rw [ha]
      apply Subset.antisymm
      · apply union_subset A.marks
        intro j hj
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp ht).2
      · intro j hj
        by_cases hjM : j ∈ M
        · exact mem_union_left _ hjM
        · obtain ⟨t,_,rfl⟩ := mem_image.mp (hf.symm ▸ (mem_sdiff.mpr ⟨A.sub hj,hjM⟩ : j ∈ H \ M))
          exact mem_union_right _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
    have hSub : (T ∩ E).image f ⊆ A.S.filter (fun y => spokes G H y = 6) := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      obtain ⟨htS,htE⟩ := mem_inter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp htS).2,(hE t).mp htE⟩
    have hCap := card_le_card hSub
    rw [card_image_of_injective _ f.injective] at hCap
    have haF : a ∈ F := mem_filter.mpr ⟨mem_univ _,by
      rw [hEq,ha]
      change loss A.S+(A.S.filter (fun y => spokes G H y = 6)).card ≤ 1 at hBudget
      omega⟩
    refine ⟨a,haF,?_,?_⟩
    · rw [ha]
      exact fun ht => A.omits (mem_filter.mp ht).2
    · rw [ha]
      exact fun hd => (A.charge (hOverlap hd)).1
  have hRows (i : Fin 10) (hi : i ∉ E) : ∃ a ∈ F, i ∉ indexedSplitClass a := by
    obtain ⟨a,ha,hiA,_⟩ := row i hi
    exact ⟨a,ha,hiA⟩
  have hCap (a : Fin 4) (ha : a ∈ F) : (indexedSplitClass a ∩ E).card ≤ 1 := by
    have hh := (mem_filter.mp ha).2
    change loss (K a)+(indexedSplitClass a ∩ E).card ≤ 1 at hh
    omega
  have hp (i : Fin 10) : splitFamilyPrivate E F i ≤ (highBarePrivateFiber G H (f i)).card := by
    by_cases hi : i ∈ E
    · simp [splitFamilyPrivate,hi]
    · unfold splitFamilyPrivate
      rw [if_neg hi]
      split
      next => exact hp3 i hi
      next hh =>
        obtain ⟨a,ha,hiA,hFour⟩ := row i hi
        exact hFour (fun hd => hh ⟨a,ha,hiA,hd⟩)
  obtain ⟨a,b,ha,hb,hSide,hStrict⟩ := split_cycle_family_overpayment E F hPos hTwo hCap hRows
  apply (Nat.not_lt_of_ge (split_cycle_family_mass_budget hH hM hMH f hf hEdges E F hSp hp hMark a b hSide ?_)) hStrict
  intro t ht
  have htF : t ∈ F := (insert_subset ha (singleton_subset_iff.mpr hb) : ({a,b} : Finset (Fin 4)) ⊆ F) ht
  have hh := (mem_filter.mp htF).2
  change loss (K t)+(indexedSplitClass t ∩ E).card ≤ 1 at hh
  change loss (K t) ≤ 1-(indexedSplitClass t ∩ E).card
  omega

#print axioms split_cycle_private_family_impossible
end Erdos151.Order67.AfterIsolation
